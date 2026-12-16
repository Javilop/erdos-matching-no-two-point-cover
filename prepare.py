#!/usr/bin/env python3
"""Materialize the certificate imports in a clean checkout. Use --check to verify only."""
from pathlib import Path
import tempfile, hashlib, argparse, json, shutil, subprocess as sp, sys

base=Path(__file__).resolve().parent
formal=base/'formal'
record=json.loads((base/'verification.json').read_text(encoding='utf-8'))['evidence']
def sha(p):
    with p.open('rb') as f:return hashlib.file_digest(f,'sha256').hexdigest()
def source(n):
    return formal/(n.replace('.','/')+'.lean')
def require(test,reason):
    if not test:raise RuntimeError(reason)

def complete(check):
    generated={n for n,entry in record.items() if entry.get('expanded')}
    missing=set()
    for n,entry in record.items():
        path=source(n)
        if path.exists():
            require(sha(path)==entry['source'],'Source was modified: '+n)
        else:
            require(n in generated and not check,'Missing source: '+n)
            missing.add(n)
    if missing:
        with tempfile.TemporaryDirectory(dir=base) as tmp:
            dest=Path(tmp)
            sp.run([sys.executable,'-B',str(base/'generate.py'),str(dest)],check=True)
            require({p.stem for p in dest.glob('*.lean')}==generated,'Unexpected generation inventory')
            for n in generated:
                require(sha(dest/(n+'.lean'))==record[n]['source'],'Mismatched generated source: '+n)
            for n in sorted(missing):
                path=source(n)
                require(not path.exists(),'Concurrent change: '+n)
                (dest/(n+'.lean')).replace(path)
    existing={p for p in formal.rglob('*.lean') if '.lake'not in p.parts}
    require(existing=={source(n) for n in record},'Unexpected Lean file in the project')
    print(f'{len(record)} source files verified, including {len(generated)} generated files.')
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    complete(parser.parse_args().check)
