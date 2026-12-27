"""Regenerate the unresolved projection partition in the current cutoff convention."""
from pathlib import Path
import sys,json,lzma,argparse
from collections import Counter
from fractions import Fraction as Q
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
from lens.check import require,words
from lens.filter import group
from arcglobal.entry import LIMITS as OLD
from bridge.angfast.cutoffs import PROVED

def generate():
    active={int(k):v for k,v in (s.split() for s in (HERE/'left.txt').read_text().splitlines())}
    require(active.items()<=words().items(),'remaining words')
    data=[]
    for l,t in PROVED.items():
        require(Q(t,OLD[l])>Q('2.393'),'normalization')
    with lzma.open(ROOT/'bridge/regions.jsonl.xz','rt') as f:
        for record in map(json.loads,f):
            k=record['map']
            if k not in active:continue
            def price(limits):
                return sum(limits[j]*w for j,_,w in record['matches'])
            ratio=Q(record['normalized_bound'])*Q(price(OLD),price(PROVED))
            if ratio<=1:continue
            record['entry_bound']=str(ratio)
            data.append(record)
    unique=group(data)
    for k in sorted(active):
        values=[Q(x['entry_bound']) for x in data if x['map']==k]
        print('Map',k,'regions',len(values),'upper ratio',float(max(values,default=0)))
    print('Total',len(data),'matching intersections',len(data)*8,'distinct measured boxes',len(unique))
    return data


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--write',action='store_true')
    p.add_argument('--export',type=Path)
    a=p.parse_args()
    encoded=''.join(json.dumps(r,separators=(',',':'))+'\n' for r in generate()).encode()
    file=HERE/'regions.jsonl.xz'
    if a.write:
        file.write_bytes(lzma.compress(encoded))
    require(encoded==lzma.decompress(file.read_bytes()),'export mismatch')
    if a.export:
        with a.export.open('xb') as f:f.write(encoded)
