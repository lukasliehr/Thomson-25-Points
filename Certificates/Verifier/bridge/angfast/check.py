"""Verify the map 60 entry box and the separate 21-cut branch."""
import argparse, json, lzma, subprocess, sys
from tempfile import TemporaryDirectory
from pathlib import Path
from fractions import Fraction

sys.path.insert(0,str(Path(__file__).resolve().parents[2]))
from bridge.angfast.packet import HERE, ROOT, SCALE, U, build, input_data
from lens.check import require, words
from arcglobal.entry import points

# Each triple gives an edge index, a cut in thousandths and the side kept (0 = lower).
BRANCH = (
    (66,900,1),(39,900,0),(55,830,0),(30,880,1),(16,920,1),
    (37,840,0),(5,880,0),(2,840,0),(24,840,0),(44,840,0),
    (49,860,1),(58,800,0),(41,830,0),(45,810,0),(25,860,1),
    (22,820,0),(50,820,1),(42,810,0),(63,810,0),(13,810,0),(8,810,0),
)
LEDGER = dict(candidate80=(1072301802680226,1277448,119629,429),
              branch60=(1072302874682261,3496576,98017,167))


def covers(box):
    """Enclose all 69 distances within .080 in the given labeling."""
    ref=points(0)[0].tolist()
    nb=words()[60].split(',')
    edges=[(i,j)for i in range(25)for j in range(i+1,25)if chr(97+j)in nb[i]]
    require(len(edges)==69 and len(box)==138)
    for (i,j),l,h in zip(edges,box[::2],box[1::2]):
        d=1000*(2-2*sum(x*y for x,y in zip(ref[i],ref[j]))).sqrt()
        require(l==580 or l<d-80,'lower endpoint')
        require(h==1175 or d+80<h,'upper endpoint')


def branch():
    """Domain of the second, independent map-60 example."""
    b=[580,1175]*69
    b[1]=880
    for e,t,side in BRANCH:
        require(b[2*e]<t<b[2*e+1])
        b[2*e+1-side]=t
    return b


def load(key):
    data=json.loads(lzma.decompress((HERE/(key+'.xz')).read_bytes()))
    require(data['map']==60 and data["tolerance"]==(6 if key=="candidate80" else 15))
    if key=='candidate80':
        covers(data['box'])
    else:
        require(key=='branch60' and data['box']==branch())
    return input_data(data)


def fast_build(work,support=False,samples=False):
    exe=work.resolve()/('samples' if samples else 'combined')
    subprocess.run(['g++','-O3','-march=native','-std=c++20','-ffp-contract=off',
                    *(['-DN25_SUPPORT'] if support else []),
                    *(['-DN25_SAMPLES'] if samples else []),
                    '-fno-math-errno','-DSPEED_AUDIT',str(ROOT/'bridge/speed/combined.cpp'),'-o',str(exe)],check=True)
    return exe


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--fast', action='store_true',help='Use bridge/speed with directed hardware rounding and integer sample audit')
    p.add_argument('--case',choices=tuple(LEDGER))
    a=p.parse_args()
    with TemporaryDirectory() as d:
        exe=(fast_build if a.fast else build)(Path(d))
        for key in ([a.case] if a.case else LEDGER):
            reply=subprocess.check_output([exe],input=load(key),text=True)
            out=tuple(map(int,reply.split()))
            m,visits,non,charge=out
            margin=Fraction(m,SCALE)-U
            print(key,'numerator',m,'margin',float(margin),'visits',visits,non,'charge',charge,flush=True)
            require(margin>0,'failed to exclude a different orbit')
            if not a.fast:require(out==LEDGER[key],'integer ledger mismatch')

if __name__=='__main__':main()
