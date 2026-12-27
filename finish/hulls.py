"""Intersect canonical hulls after the latest complete map exclusions."""
from collections import Counter
import csv, io, sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
from rigorous.hulls import classes, words, require


def ledger():
    source=words(HERE/'left.txt')
    require(source.items()<=words(ROOT/'bridge/left.txt').items(),'checkpoint')
    with (ROOT/'bridge/hulls.csv').open() as f:
        allowed={row['hull'] for row in csv.DictReader(f)}
    proposed=csv.DictReader(io.StringIO(classes(source,independent=True))) if source else []
    valid=[r for r in proposed if r['hull'] in allowed]
    require(all(int(r['quads'])<=3 and r['max_incidence']=='1' for r in valid),'hull condition')
    print('For a different minimizing orbit, simplicial',len(source),
          'other classes by quadrilateral count',dict(Counter(r['quads'] for r in valid)),
          'total at most',len(valid)+len(source))
    return valid


if __name__=='__main__':
    fields=['quads','map','remove','fours','sevens','max_incidence','adjacent','hull']
    found=ledger()
    dst=HERE/'hulls.csv'
    if sys.argv[1:]==['--write']:
        with dst.open('w') as stream:
            out=csv.DictWriter(stream,fieldnames=fields,lineterminator='\n')
            out.writeheader()
            out.writerows(found)
    else:
        require(not sys.argv[1:],'invalid arguments')
        with dst.open() as stream:require(list(csv.DictReader(stream))==found,'hull ledger')
