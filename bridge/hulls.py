"""Re-enumerate the untriangulated hulls after excluding 66 and 13002487."""
import csv
from collections import Counter
import io
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0,str(ROOT))
from rigorous.hulls import classes, words, require


def ledger():
    data = words(ROOT/'closing/left.txt')
    require(len(data)==13 and {66,13002487}<=data.keys(), 'previous checkpoint')
    del data[66]
    del data[13002487]
    require(data == words(HERE/'left.txt'), 'new words')
    profiles = Counter((v.count(4),v.count(7)) for v in
                       [list(map(len,word.split(','))) for word in data.values()])
    require(profiles == {(0,0):10,(0,1):1},'degree counts')
    for k, word in data.items():
        expected = {5:13,6:11,7:1} if k==1912 else {5:12,6:13}
        require(Counter(map(len,word.split(','))) == expected,'simplicial degrees')
    all_rows = csv.DictReader(io.StringIO(classes(data,independent=True)))
    with open(ROOT/'refined/hulls.csv',newline='') as f:
        allowed = {r['hull'] for r in csv.DictReader(f)}
    # Match the canonical unsplit word, never just the representative map ID.
    rows = [r for r in all_rows if r['hull'] in allowed]
    counts = Counter(int(r['quads']) for r in rows)
    require(counts == {1:24,2:19,3:6},'unsplit counts')
    for r in rows:
        q = int(r['quads'])
        require(Counter(map(len,r['hull'].split(','))) == {5:12+2*q,6:13-2*q},
                'nonsimplicial degrees')
        require(r['max_incidence']=='1','quadrilaterals must be vertex-disjoint')
    print('Simplicial',len(data),'nonsimplicial',len(rows),'total at most',len(data)+len(rows))
    return rows


if __name__=='__main__':
    rows = ledger()
    if sys.argv[1:] == ['--write']:
        with (HERE/'hulls.csv').open('x') as out:
            w = csv.DictWriter(out,fieldnames=list(rows[0]),lineterminator='\n')
            w.writeheader()
            w.writerows(rows)
    else:
        require(not sys.argv[1:], 'only --write is supported')
        with (HERE/'hulls.csv').open() as f:
            require(list(csv.DictReader(f)) == rows, 'ledger')
