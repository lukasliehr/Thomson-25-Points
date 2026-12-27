"""Generate floating-point search starts and boxes from the published lens files."""
import argparse
from pathlib import Path
import numpy as np
import sys
ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT))
from closing.search import search
from lens import union

def setup(folder, key, width=None):
    """Use a map ID for the whole map, and ID_PATH to select a particular lens leaf."""
    num, _, path = key.partition('_')
    num = int(num)
    folder.mkdir(exist_ok=True, parents=True)
    name = folder / (key + ('_w%d' %width if width is not None else ''))
    header, rows = search.decode((ROOT / "lens" / ('tighter.xz' if num in [59,60] else 'union.xz')).read_bytes(), 9842)
    while True:
        j = int(header.readline())
        references = [header.readline().split() for _ in range(14)]
        pending = [('', np.tile([580,1175], (69,1)))]
        chosen = None
        while pending:
            suffix, box = pending.pop()
            k = header.readline().split()
            if k[0] == "S":
                e,t = map(int,k[1:])
                for b in (1,0):
                    sub = box.copy()
                    sub[e,1-b] = t
                    pending.append((suffix + str(b), sub))
                continue
            row = next(rows)
            if chosen is None and suffix.startswith(path):
                chosen = row.copy(), box
        if j==num:
            break
    row, box = chosen
    if not path:
        box = np.tile([580,1175], (69,1))
    word = search.words()[j]
    nb = word.split(',')
    pairs = sorted([(i,k) for i in range(25) for k in range(i+1,25)],key=lambda p: chr(97+p[1]) not in nb[p[0]])
    centers = []
    with Path(str(name)+'.ref').open('w') as f:
        for label, letters in references:
            perm = [ord(c)-97 for c in letters]
            H = np.array([[float(x.mid()) for x in z] for z in union.projector(int(label))])
            M = np.array([[float(x.mid()) for x in z] for z in union.points(int(label))[0].tolist()])[perm]
            centers.append(M)
            print(22 - union.LIMITS[int(label)]/1e5,*[H[perm[i],perm[k]] for i,k in pairs], file=f)
    def score(p):
        r0 = np.array([np.linalg.norm(p[i]-p[k]) for i,k in pairs[:69]])
        r1 = np.array([np.linalg.norm(p[i]-p[k]) for i,k in pairs[69:]])
        return max(0, r0.max()-1.175, .925-r1.min()) + 1e-4*r0.sum()
    best = min(range(len(centers)),key=lambda i:score(centers[i]))
    if width is not None:
        p = centers[best]
        for e,(i,k) in enumerate(pairs[:69]):
            r = 1000*np.linalg.norm(p[i]-p[k])
            box[e,0] = max(box[e,0], int(np.floor((r-width)/2.5))*2.5 // 5 * 5)
            box[e,1] = min(box[e,1], int(np.ceil((r+width)/5))*5)
    print(key,'chosen',best,references[best],score(centers[best]),flush=True)
    assert (box[:,1]>box[:,0]).all()
    with Path(str(name)+'.domain').open('w') as f:
        print(word,file=f)
        np.savetxt(f,box,fmt='%i')
        np.savetxt(f, centers[best])
    w = row[2:16].astype(float)
    beta = row[0]/1e5*w/w.sum()
    np.r_[row[16:]/2**26,beta if path else .05*beta].tofile(str(name)+'.start')
    return name

if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('folder',type=Path)
    p.add_argument('ids', nargs='+')
    p.add_argument('--width',type=int)
    p.add_argument('--wide',action='store_true')
    a = p.parse_args()
    search.set_limits(a.wide)
    for k in a.ids:
        setup(a.folder,k,a.width)
