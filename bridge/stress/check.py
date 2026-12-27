"""Replay the exact angular comparison on maps 59 and 60, using the stored witnesses."""
from pathlib import Path
from fractions import Fraction
from tempfile import TemporaryDirectory
import subprocess
import lzma

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]

def word(label=60):
    return dict(row.split() for row in (ROOT/'refined'/'left.txt').read_text().splitlines())[str(label)]

def verify(blob,cut,eps,label=60):
    with TemporaryDirectory() as work:
        exe=Path(work)/'verify'
        subprocess.run(['g++','-O3','-march=native','-std=c++20',str(HERE/'verify.cpp'),'-o',str(exe)],check=True)
        cmd=[str(exe),word(label),str(cut),str(eps)]
        out=subprocess.run(cmd,input=lzma.decompress(blob),stdout=subprocess.PIPE,check=True)
    m,visits,loss,old=map(int,out.stdout.split())
    U=Fraction('243.8127603')
    if not Fraction(m,2**42)>U>Fraction(old,2**42):
        raise RuntimeError('strict comparisons failed')
    print(f'Map {label}, r(0,1) >= {cut}/1000, {visits} boxes, rounding loss {loss}/2^42')
    print(f'Energy >= {m}/2^42. Margin {float(Fraction(m,2**42)-U):.10f}.')
    print(f'Fixed witness score without the new terms <= {old}/2^42.')
    return m,visits,loss,old

def transported_edge():
    perm=[24,20,18,16,23,22,21,11,19,9,17,7,15,14,13,12,3,10,2,8,1,6,5,4,0]
    rows=word(59).split(',')
    if sorted(perm)!=list(range(25)):
        raise RuntimeError('invalid permutation')
    for i,neighbors in enumerate(rows):
        image=''.join(chr(97+perm[ord(c)-97]) for c in neighbors)
        target=rows[perm[i]]
        if len(image)!=len(target) or image not in target*2:
            raise RuntimeError('invalid map automorphism')
    return tuple(sorted(perm[:2]))

if __name__=='__main__':
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--map',type=int,choices=[59,60])
    args=parser.parse_args()
    for label,cut,eps,expected in [
        (59,885,58,(1072302486000096,2427916,499,1072180641297808)),
        (60,880,50,(1072304399929327,2473240,433,1072220310960345))
    ]:
        if args.map not in (None,label):
            continue
        blob=(HERE/f'slab{label}_{cut}.xz').read_bytes()
        if verify(blob,cut,eps,label)!=expected:
            raise RuntimeError('ledger mismatch')
        if label==59:
            print('The automorphism carries the restriction to',transported_edge())
