"""Recompute the two outer charts using the stored Gram matrices and the folded cover."""
import argparse
from pathlib import Path
import subprocess
import sys
import tempfile
import time

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))
from wide import check
from wide.chart import LABELS, shells, radius
from wide.entry import check as entry
from softplus.proof import A, base, positive, Mat, eye, require
from bridge.shells import schur, witnesses, symmetry
from bridge.cover import remainders

# The source archives also supply starting matrices for extra comparisons.
# Only the following original polynomials need to be verified and used directly.
KEEP = {
    0: [0,58,1,33,4,3,2,19,7,14,23,24,45,11,25,8,30],
    1: [0,68,3,26,14,4,16,18,2,28,6,8,25,27,39],
}


def alternative():
    """Keep 293 original majorants and replace seven for the extra comparison."""
    alpha = check.majorants(0, 1).copy()
    changed = []
    for line in (HERE/'seven.txt').read_text().splitlines():
        number, *coefficients = line.split()
        i = int(number)
        require(0 <= i < len(alpha) and len(coefficients) == 12)
        alpha[i] = list(map(float.fromhex, coefficients))
        changed.append(i)
    require(len(changed) == len(set(changed)) == 7 and np.isfinite(alpha).all())
    return alpha, changed


def seven(root, pool):
    """Use exactly the original four-variable check for each modified pair."""
    alpha, changed = alternative()
    limit = shells(0)[1][1]*A("1.00001")
    sep = check.separations(0)

    def one(i):
        r, cot = sep[i]
        numbers = [check.down(cot), check.up(cot), check.up(limit*limit/4),
                   check.down((A(".5838")/r)**2), *alpha[i]]
        line = str(i) + ' ' + ' '.join(repr(float(x)) for x in numbers) + '\n'
        q = subprocess.run([root/'remainder'], input=line, capture_output=True, text=True, check=True)
        name, status, boxes, _depth = q.stdout.split()
        require(status == 'VERIFIED' and name == str(i), f'additional majorant {i}')
        return int(boxes)

    print('Seven additional majorants',sum(pool.map(one,changed)),'boxes',flush=True)


def sites(label):
    """Bounds for the weak tangent rows and the operator norms of their complements."""
    V = base(label)[0].tolist()
    rows = []
    for i in range(25):
        x, y = V[2*i:2*i+2]
        M = Mat([x[7:], y[7:]])
        op = float(np.linalg.norm(check.numeric(M), 2)) + 1e-8
        positive((eye(2)*A(op)**2 - M*M.transpose()) * 65536)
        values = x[:7] + y[:7]
        mid = list(map(float, values))
        require(sum(abs(a-A(b)) for a,b in zip(values,mid)) < A('1e-12'))
        rows.append(mid+[op])
    # If all row norms are at most .405, the product inequality forces
    # |z| < .48699999, leaving room for the restoring rotation.
    a, m = A('.48699999')**2, A('.405')**2
    require(m > a/2 and m < a and a + m*(a-m)/4 > A('.49')**2)
    require(a + a*a/16 > A('.49')**2)
    return np.array(rows)


def build(root):
    flags = check.FLAGS.copy()
    subprocess.run(['g++', *flags, '-pthread', HERE/'cover.cpp', '-o', root/'fold'], check=True)


def data(label, original, extra, local, threads, width):
    signs = symmetry.certify(label)
    V = sites(label)
    high = shells(label)[1][1]
    require(high.contains(A('.49')))
    planes = check.halfspaces(label, high, base=symmetry.folded_lines(label))
    require(np.min(planes[:,7]) > 0)
    # Choose the broadest polynomials first. The proof never depends on their ranking.
    q = symmetry.reflected(original+extra, signs)
    n = len(q)//2
    order = [0,1,n,n+1,2,3,4,5,6,7]
    order += sorted(set(range(len(q)))-set(order))
    require(sorted(order)==list(range(len(q))))
    ps = [q[j] for j in order] + symmetry.reflected(local, signs)
    header = [7,check.down(high),len(planes),len(ps),width,threads,len(q)]
    return np.concatenate([header,V.ravel() if local else [],planes.ravel(),*map(check.tensors,ps)]).astype('<f8')


def needed(label):
    return sorted(set(KEEP[label]) | set(schur.SEEDS[label]) | witnesses.needed(label))


def sources(label, packed):
    if packed is None:
        yield from enumerate(check.stored(label,1))
    else:
        payload = (packed/f'{label}_1.xz').read_bytes()
        yield from zip(needed(label), check.decode(payload), strict=True)


def certificates(label, so, packed=None):
    shell = check.Shell(label,1,so)
    lookup, original, extra = {}, {}, []
    for i,c in sources(label,packed):
        if i in KEEP[label]:
            symmetry.check_weights(*c[2:])
            original[i] = shell.prove(*c)
        if i in witnesses.needed(label):
            lookup[i] = c
        for proposal in schur.extra(shell, i, c):
            symmetry.check_weights(*proposal[2:])
            extra.append(shell.prove(*proposal))
    extra.extend(witnesses.verified(shell,lookup,490))
    if label == 0:
        special = check.Shell(0,1,so,alpha=alternative()[0])
        cert, = check.decode((HERE/'direction.xz').read_bytes())
        symmetry.check_weights(*cert[2:])
        extra.insert(0,special.prove(*cert))
    local = witnesses.verified(shell,lookup,487) if label==1 else []
    return [original[i] for i in KEEP[label]], extra, local


def outer(root, so, label, jobs, packed):
    original, extra, local = certificates(label, so, packed)
    print(label, 'original', len(original), 'additional', len(extra), 'conditional', len(local), flush=True)
    file = root/f'input{label}'
    data(label,original,extra,local,jobs,.00008).tofile(file)
    result = subprocess.run([root/'fold',file,root/f'failures{label}','1'],text=True,capture_output=True)
    print(result.stdout.splitlines()[0] if result.stdout else result.stderr, flush=True)
    require(result.returncode == 0 and result.stdout.splitlines()[0].endswith(' open 0'), 'cover')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs',type=int,default=1)
    parser.add_argument('--part', choices=['outer','six','remainders'])
    parser.add_argument('--label',type=int,choices=LABELS)
    parser.add_argument('--packed',type=Path,help='read the two reduced outer archives made by pack.py')
    args = parser.parse_args()
    require(args.jobs>0 and sys.byteorder=='little', 'environment')
    if args.part=='outer':
        require(args.label in (None,0,1))
    with tempfile.TemporaryDirectory() as tmp, check.ThreadPoolExecutor(args.jobs) as pool:
        root = Path(tmp)
        so = check.build(root)
        build(root)
        if args.part in (None,'remainders'):
            remainders.build(root)
        for label in LABELS if args.label is None else [args.label]:
            for number in (0,1):
                key = 'outer' if label in (0,1) and number==1 else 'six'
                if args.part not in (None,'remainders',key):
                    continue
                start = time.monotonic()
                print('Label',label,'shell',number,flush=True)
                if args.part in (None,'remainders'):
                    print('300 remainders',check.remainders(label,number,root,pool),'boxes',flush=True)
                    if label==0 and number==1:
                        seven(root,pool)
                if args.part in (None,key):
                    if key=='outer':
                        outer(root,so,label,args.jobs,args.packed)
                    else:
                        shell = check.Shell(label,number,so)
                        ps = [shell.prove(*c) for c in check.stored(label,number)]
                        print(len(ps),'matrices',check.cover(label,number,ps,root,args.jobs),flush=True)
                print('Elapsed',round(time.monotonic()-start,1),'seconds',flush=True)
        if args.part is None and args.label is None:
            for label in LABELS:
                print(label,'radius',float(radius(label)),'projection cutoff',float(entry(label)))
        else:
            print('Partial check only.')


if __name__=='__main__':
    main()
