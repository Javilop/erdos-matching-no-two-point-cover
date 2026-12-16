#!/usr/bin/env python3
"""Fresh Lean build, split only at imports. No previous project cache is used."""
import concurrent.futures as cf
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
LAYERS = (ROOT / 'formal',)
FILES = {'.'.join(p.relative_to(LAYERS[0]).with_suffix('').parts):p for p in LAYERS[0].rglob('*.lean') if '.lake' not in p.parts}
sys.setrecursionlimit(12000)
PINS = json.loads((LAYERS[0] / 'lake-manifest.json').read_text())['packages']
SOURCES = {k: v['source'] for k, v in json.loads((ROOT / 'verification.json').read_text())['evidence'].items()}
EXPECTED = set((LAYERS[0] / 'Axiomas.txt').read_text().splitlines())
EXPECTED_COUNT = sum(len(re.findall(rb'^#print axioms ', p.read_bytes(), re.M)) for p in FILES.values())
REPORT = re.compile(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)$")
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
SHARDS = {'Bb8': 2, 'Bab8': 2, 'Baa8': 2, 'Bb9': 5, 'Bab9': 6, 'Baa9': 8, 'Lo22Bb7': 1, 'Lo22Bab7': 2, 'Lo22Baa7': 2}
REF = 'Three.FK.'
FINAL = ('EMC.HMThreshold', 'DiagonalLink', 'SpineHM', 'Point22', 'MainFK')

def require(test, message):
    if not test:
        raise RuntimeError(message)


def sha(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def imports(path):
    with path.open('rb') as src:
        lines = src.read(262144).decode('utf-8', 'ignore')
    return set(re.findall(r'^(?:(?:public|private|meta) +)?import[ \t]+(?:all +)?([\w.]+)', lines, re.M))


DEPS = {n: imports(p) & FILES.keys() for n, p in FILES.items()}


@functools.cache
def closure(name):
    return {name}.union(*(closure(i) for i in DEPS[name]))


def union(names):
    return set().union(*(closure(n) for n in names))


def plan():
    """Disjoint jobs with dependencies inside the current workflow run."""
    common = ['KernelRfl','Censo','InductAll','Primeros','Grid8Start','Grid9Start','Lo22Start']
    work = {'common': union(common)}
    needs = {'common': []}
    work['basic'] = union(['DirectHM','MatchingTwo','Point19']) - work['common']
    needs['basic'] = ['common']
    for group,n in SHARDS.items():
        tables = {s for s in FILES if re.fullmatch(group+r'Ledger\d+',s)}
        work[group] = union(tables)-work['common']
        needs[group] = ['common']
        for j in range(n):
            key = f'{group}-part{j+1}'
            work[key] = {s for s in FILES
                         if (m:=re.fullmatch(group+r'(?:(Walk)|(Exit))(\d+)',s)) and
                         (int(m[3])-int(bool(m[1])))%n==j}
            needs[key]=['common',group]
    needs['report']=list(work)
    work['report']=FILES.keys()-set().union(*work.values())
    require(len(FILES)==sum(map(len,work.values())),'overlapping groups')
    require(FILES.keys()==SOURCES.keys()==closure('MainFK'),'inventory mismatch')
    for key,members in work.items():
        available=members.union(*(work[g] for g in needs[key]))
        require(members and not union(members)-available,'incomplete inputs to '+key)
        if key!='report':
            require(not any('.' in n for n in members),'private module-interface files must stay in the report job')
    require(set(FINAL)<=work['report'],'final theorems must be rebuilt')
    require(all(n.startswith('EMC.') or n.endswith('Close') or n in
        ('Pieza8','Pieza9','Point22','Extension','DiagonalLink','SpineHM','MainFK') for n in work['report']),
        'unassigned work in the final batch')
    return work,needs


def reports(text):
    lines = []
    for line in text.splitlines():
        if match := REPORT.fullmatch(line):
            names = set((match[2] or '').split(', ')) - {''}
            require(names <= ALLOWED and line in EXPECTED, f'unknown axiom report: {line}')
            lines.append(line)
    return lines


def batch(names, work, env, jobs):
    # Never substitute a downloaded project build for any file owned by this batch.
    def build(name):
        start = time.monotonic()
        path = FILES[name]
        obj = work / (name.replace('.', '/') + '.olean')
        obj.parent.mkdir(exist_ok=True,parents=True)
        require(not obj.exists(), f'pre-existing object {name}')
        dest = obj.with_suffix('.lean')
        shutil.copyfile(path, dest)
        require(sha(dest) == SOURCES[name], 'changed source ' + name)
        cmd = ['lean', '-t0', '-j2', '-s262144', '-o', str(obj.relative_to(work)), str(dest.relative_to(work))]
        result = sp.run(cmd, cwd=work, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
        if result.returncode or name in FINAL:
            print(result.stdout, flush=True)
        result.check_returncode()
        lines = reports(result.stdout)
        count = len(re.findall(rb'^#print axioms ', dest.read_bytes(), re.M))
        require(len(lines) == count, 'missing axiom reports for ' + name)
        return dict(source=SOURCES[name], olean=sha(obj), axioms=lines,
                    seconds=round(time.monotonic() - start, 2))

    pending, running, done = set(names), {}, {}
    with cf.ThreadPoolExecutor(max_workers=jobs) as pool:
        while pending or running:
            ready = [n for n in pending if not (DEPS[n] & names) - done.keys()]
            for n in sorted(ready)[:jobs - len(running)]:
                pending.remove(n)
                running[pool.submit(build, n)] = n
            require(running, 'cyclic imports')
            for task in cf.wait(running, return_when=cf.FIRST_COMPLETED)[0]:
                name = running.pop(task)
                done[name] = task.result()
                print(f"{len(done)}/{len(names)}  {name}  {done[name]['seconds']:.2f} s", flush=True)
    return done


def verify_comparison(work, env, out):
    """Check all the A_i in the comparison with Conjecture 3 for s = 2."""
    name = "CheckConjecture"
    shutil.copyfile(ROOT / "review" / (name + ".lean"), work / (name + ".lean"))
    result = sp.run(["lean", "-t0", "-j2", "-s262144", "-o", name + ".olean", name + ".lean"],
                    cwd=work, env=env, stdout=sp.PIPE, stderr=sp.STDOUT, text=True)
    print(result.stdout, flush=True)
    result.check_returncode()
    expected = [f"'Three.FK.Review.{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for decl in ["admissible_Ai", "equality", "conjecture_three_matching_two"]]
    lines = [line for line in result.stdout.splitlines() if REPORT.fullmatch(line)]
    require(lines == expected and "sorryAx" not in result.stdout, "unexpected comparison axiom report")
    replay = sp.run(["leanchecker", "-v", name], cwd=work, env=env, text=True,
                    stdout=sp.PIPE, stderr=sp.STDOUT)
    print(replay.stdout, flush=True)
    replay.check_returncode()
    require("replaying " + name in replay.stdout, "missing replay of the comparison")
    (out / "CheckConjecture.txt").write_text(result.stdout)
    (out / "CheckConjecture-replay.txt").write_text(replay.stdout)
    return lines


def final_check(work, env, all_data, out):
    require(all_data.keys() == FILES.keys(), 'incomplete project')
    lines = [line for n in sorted(all_data) for line in all_data[n]['axioms']]
    require(EXPECTED and len(lines) == EXPECTED_COUNT and set(lines) == EXPECTED, 'axiom inventory mismatch')
    for n in FINAL:
        sp.run(['leanchecker', '-v', n], cwd=work, env=env, check=True)
    comparison = verify_comparison(work, env, out)
    names=[REF+tag for tag in re.findall(r'^theorem (\w+)',FILES['MainFK'].read_text(),re.M)]
    require(len(set(names))==len(names) and
        {REF+t for t in ('conjecture_three_s_two','maximum_exact','maximum_restricted',
                         'extremizers','labelled','boundary')}<=set(names),'missing result')
    audit=work/'CheckPublished.lean'
    audit.write_text('import MainFK\n'+''.join(f'#check {n}\n#print axioms {n}\n' for n in names))
    check=sp.run(['lean','-t0','-j2','-s262144',audit.name],cwd=work,env=env,
        stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    print(check.stdout,flush=True)
    check.check_returncode()
    focus=reports(check.stdout)
    false_cases=[(16,5,2257),(17,5,2975),(22,7,91310),(25,8,584826),(28,9,3758042),(31,10,24229779)]
    src=work/'Altered.lean'
    src.write_text('import MainFK\n'+''.join(
        f'example : Three.FK.restricted {n} {r} = {wrong} := Three.FK.example{n}\n'
        for n,r,wrong in false_cases))
    neg=sp.run(['lean','-t0','-j2','-s262144',src.name],cwd=work,env=env,
        stdout=sp.PIPE,stderr=sp.STDOUT,text=True)
    require(neg.returncode!=0 and neg.stdout.count('error: Type mismatch')==len(false_cases)
            and all(str(wrong) in neg.stdout for _,_,wrong in false_cases),'negative controls failed: '+neg.stdout[:600])
    (out/'negative-controls.txt').write_text(neg.stdout)
    print('Rejected all six altered maxima.',flush=True)
    require([REPORT.fullmatch(line)[1] for line in focus] == names, 'missing final queries')
    (out / 'main-results.txt').write_text(check.stdout)
    (out / 'all-axioms.txt').write_text('\n'.join(lines) + '\n')
    header = (f"Commit {os.environ['GITHUB_SHA']}\nRun {os.environ['GITHUB_RUN_ID']}\n"
              f"{len(all_data)} project modules built from source, {len(lines)} axiom queries, "
              f"{len(EXPECTED)} distinct reports.\n"
              "Kernel replay passed on the threshold, bridge, 22-point base, main statements and comparison.\n"
              "Checked all constructions in Conjecture 3 for s = 2. Six altered maxima rejected.\n")
    print(header, flush=True)
    with open(os.environ['GITHUB_STEP_SUMMARY'], 'a') as summary:
        summary.write('## Matching number two and covering number at least three\n\n' + header + '\n~~~text\n' + '\n'.join([*comparison, *focus]) + '\n~~~\n')
    (out / 'summary.txt').write_text(header)
    (out / 'build.json').write_text(json.dumps(all_data, sort_keys=True, indent=2) + '\n')


def pack(folder, members, target):
    sp.run(['tar', '-I', 'zstd -T2 -3', '-cf', str(target), '--', *sorted(members)],
           cwd=folder, check=True)


def unpack(archive, folder):
    sp.run(['tar', '--zstd', '-xf', str(archive), '--no-same-owner', '--no-same-permissions'],
           cwd=folder, check=True)
    archive.unlink()  # only this job's private download


def libraries(folder, outgoing, incoming, is_common):
    """Use only the libraries obtained from pinned dependencies by the first job."""
    folder.mkdir()
    if is_common:
        for pkg in PINS:
            name = pkg['name']
            repo = LAYERS[0] / '.lake/packages' / name
            revision = sp.check_output(['git', 'rev-parse', 'HEAD'], cwd=repo, text=True).strip()
            require(revision == pkg['rev'], f'wrong revision of {name}')
            sp.run(['git', 'diff', '--exit-code', '--quiet', 'HEAD'], cwd=repo, check=True)
            print(name, revision, flush=True)
            lib = repo / '.lake/build/lib/lean'
            if lib.is_dir():
                shutil.copytree(lib, folder / name)
        pack(folder, [p.name for p in folder.iterdir()], outgoing / 'libraries.tar.zst')
    else:
        unpack(incoming / 'libraries.tar.zst', folder)
    libs = [folder / p['name'] for p in PINS if (folder / p['name']).is_dir()]
    require(folder / 'mathlib' in libs, 'Mathlib missing')
    prefix = Path(sp.check_output(['lean', '--print-prefix'], text=True).strip())
    return libs + [prefix / 'lib/lean']


def main(group):
    groups, needs = plan()
    if group == 'plan':
        for name, members in groups.items():
            print(name, len(members), 'needs', ', '.join(needs[name]) or 'no local objects')
        return
    base = Path(os.environ['RUNNER_TEMP']).resolve()
    incoming, work, outgoing = (base / n for n in ('incoming', 'work', 'outgoing'))
    work.mkdir()
    outgoing.mkdir()
    version = sp.check_output(['lean', '--version'], text=True).strip()
    require('version 4.33.1,' in version and '819816b2e0a3bf405af45ae5c7af2491d8f5bee6' in version,
            'unexpected Lean version ' + version)
    print(group, version, os.environ['GITHUB_SHA'], flush=True)
    libraries_dir = base / 'deps'
    libraries_path = libraries(libraries_dir, outgoing, incoming, group == 'common')
    env = dict(os.environ, LEAN_NUM_THREADS='2',
               LEAN_PATH=os.pathsep.join(map(str, [work, *libraries_path])))
    identity = dict(sha=os.environ['GITHUB_SHA'], run=os.environ['GITHUB_RUN_ID'], lean=version)
    data = {}
    for g in needs[group]:
        doc = json.loads((incoming / (g + '.json')).read_text())
        archive = incoming / (g + '.tar.zst')
        require(doc['identity'] == identity and doc['archive'] == sha(archive), 'wrong input ' + g)
        require(doc['modules'].keys() == groups[g], 'wrong module list ' + g)
        unpack(archive, work)
        data.update(doc['modules'])
    require({p.name for p in work.iterdir()} == {n + '.olean' for n in data}, 'unexpected inputs')
    for n, entry in data.items():
        require(entry['source'] == SOURCES[n] and entry['olean'] == sha(work / (n + '.olean')),
                f'wrong source or object digest for {n}')
    print(f'Checked {len(data)} inputs. Building {len(groups[group])} modules.', flush=True)
    # Large imported environments share memory. Assemble the final modules one at a time.
    fresh = batch(groups[group], work, env, 1 if group == 'report' else 2 if '-part' in group else 3)
    if group == 'report':
        final_check(work, env, {**data, **fresh}, outgoing)
    else:
        target = outgoing / (group + '.tar.zst')
        pack(work, [n + '.olean' for n in fresh], target)
        doc = dict(identity=identity, archive=sha(target), modules=fresh)
        (outgoing / (group + '.json')).write_text(json.dumps(doc, sort_keys=True) + '\n')


if __name__ == '__main__':
    main(sys.argv[1])
