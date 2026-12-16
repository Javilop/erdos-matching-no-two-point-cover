"""Verify the definition bodies in Enunciado.lean against an exact upstream revision.
This is a provenance check. Only compilation of the theorems verifies the mathematics.
A directory with Finite.lean and 1020.lean can be given instead of using the network.
"""
from pathlib import Path
from hashlib import sha256
from urllib.request import urlopen
import sys
REV = '9097e2f90e66d2f6244209cb1c07f7120d17ec53'
BASE = 'https://raw.githubusercontent.com/google-deepmind/formal-conjectures/' + REV + '/'
files = [
    ('FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean',
     '0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a',
     ['def HasHypergraphMatching ', 'noncomputable def extremalNumber ']),
    ('FormalConjectures/ErdosProblems/1020.lean',
     '477ea4a01b6644e5927875c802603c8d18bbb6b0571790a03b8e3f3d0ef32957',
     ['noncomputable def f '])]
def main():
    proof = Path(__file__).with_name('Enunciado.lean').read_text(encoding='utf-8')
    for path, digest, names in files:
        if len(sys.argv) > 1:
            raw = (Path(sys.argv[1]) / Path(path).name).read_bytes()
        else:
            with urlopen(BASE + path, timeout=40) as fd:
                raw = fd.read()
        if sha256(raw).hexdigest() != digest:
            raise ValueError('Different source '+path)
        text = raw.decode('utf-8')
        for s in names:
            body = text[text.index(s):].split('\n\n')[0]
            if proof.count(body + '\n') != 1:
                raise ValueError('Mismatch ' + s)
            print('OK', s.strip())
    print('Formal Conjectures', REV)
if __name__ == '__main__':
    main()
