"""Apply the new necessary inequalities to the verified projection partition."""
from collections import Counter
from fractions import Fraction as Q
import argparse
import json
import lzma
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from lens.check import require, U, words
from lens.corridor import edge_list
from lens.filter import group
from arcglobal.entry import LIMITS as OLD
from wide.entry import LIMITS, check

SHORT = {59: {(0,1):885, (20,24):885}, 60: {(0,1):880}}


def frontier():
    maps = {int(k):v for k,v in (s.split() for s in (HERE/'left.txt').read_text().splitlines())}
    require(len(maps)==11 and maps.items()<=words().items(), 'word coverage')
    for label,cut in LIMITS.items():
        check(label)
        require(Q(cut,OLD[label])>Q('1.924'), 'cutoff ratio')
    rows, seen, original, removed = [], set(), Counter(), Counter()
    with lzma.open(ROOT/'lens/open.jsonl.xz','rt') as f:
        for record in map(json.loads,f):
            k = record['map']
            if k not in maps:
                continue
            original[k] += 1
            require(record['leaf'] not in seen,'duplicate region')
            seen.add(record['leaf'])
            cuts = {i:(a,b) for i,a,b in record['cuts']}
            require(all(a<b for a,b in cuts.values()), 'input cut')
            for pair,cap in SHORT.get(k,{}).items():
                e = edge_list(maps[k]).index(pair)
                a,b = cuts.get(e,(580,1175))
                cuts[e] = a,min(b,cap)
            if any(a>=b for a,b in cuts.values()):
                removed['edges'] += 1
                continue
            record['cuts'] = [(i,*cuts[i]) for i in sorted(cuts)]
            q = (U-Q(record['numerator'],1<<42))*Q(100000,record['b'])+600*Q('5.1e-10')
            def factor(limits):
                den = sum(limits[j]*w for j,_,w in record['matches'])
                return q*Q(100000*sum(w for _,_,w in record['matches']),den)
            require(factor(OLD) == Q(record['normalized_bound']), 'old projection')
            value = factor(LIMITS)
            if value <= 1:
                removed['projection'] += 1
                continue
            record['wide_bound'] = str(value)
            rows.append(record)
    require(sum(original.values())==1955 and original.keys()==maps.keys(), 'frontier count')
    print('Before edge and distance tests',sum(original.values()),'removed',dict(removed))
    require(len(rows)==1955 and not removed, 'unchanged leaf counts on the eleven maps')
    for k in sorted(maps):
        values = [Q(row['wide_bound']) for row in rows if row['map']==k]
        limit = Q({59:'3.062',60:'3.057'}.get(k,'4.094'))
        require(values and max(values)<limit, ('new normalized projection',k))
        print(k,len(values),float(max(values,default=0)))
    distinct = len(group(rows))
    require(distinct==10383,'measured intervals')
    print('Remaining',len(rows),'chart intersections',8*len(rows),'distinct length boxes',distinct)
    return rows


def chart_tasks(rows):
    """Use the new cuts and the original first-harmonic factors in the same chart."""
    from bridge.rank.check import domains
    keyed = {row['leaf']:row for row in rows}
    for record,raw in domains():
        if record['leaf'] in keyed:
            yield keyed.pop(record['leaf']),raw
    require(not keyed, 'chart coverage')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--export',type=Path,help='write a new JSONL file')
    args = parser.parse_args()
    rows = frontier()
    encoded = ''.join(json.dumps(row,separators=(',',':'))+'\n' for row in rows).encode()
    require(encoded == lzma.decompress((HERE/'regions.jsonl.xz').read_bytes()), 'updated export')
    if args.export:
        with args.export.open('xb') as f:
            f.write(encoded)
