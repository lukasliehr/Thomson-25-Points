"""Replay full binary covers for labelled triangulations in the high branch."""
from pathlib import Path
import argparse
from concurrent.futures import ThreadPoolExecutor
import hashlib
import io
import lzma
import os
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
DIGEST='5db141e66780763c241d99708b96f373ccbd68703a2cd7d6bef5defcd92cb124'
SIZE=4*(13*25*16+25+69*(5+24))
CUTOFF=2438127603


def require(ok):
    if not ok:
        raise ArithmeticError("graph coverage failed")


def covered():
    """Match stored row IDs and words, independently of any proposed set subtraction."""
    raw=lzma.decompress((HERE.parent/'fast/high.out.xz').read_bytes())
    require(hashlib.sha256(raw).hexdigest()==DIGEST)
    batch=raw.decode('ascii').splitlines()
    out={}
    for line in (HERE/'closed.txt').read_text().splitlines():
        i,w=line.split()
        i=int(i)
        require(i not in out and 0<=i<len(batch) and batch[i].split()==['25',w])
        out[i]=w
    require(len(out)>0)
    return out


def split_records(payload):
    """Split only at graph boundaries. Each worker checks every node of its trees."""
    f=io.BytesIO(payload)
    records={}

    def visit(depth):
        require(depth<=40)
        tokens=f.readline().split()
        if len(tokens)==3 and tokens[0]==b'S':
            return visit(depth+1)+visit(depth+1)
        require(len(tokens)==2 and tokens[0]==b'L' and len(f.read(SIZE))==SIZE)
        return 1

    n=int(f.readline())
    for _ in range(n):
        pos=f.tell()
        idx=int(f.readline())
        require(idx not in records)
        count=visit(0)
        records[idx]=(count,payload[pos:f.tell()])
    require(n>0 and f.read()==b'')
    return records


def replay(jobs=1):
    require(sys.byteorder=='little' and jobs>=1)
    words=covered()
    records=split_records(lzma.decompress((HERE/'trees.xz').read_bytes()))
    require(records.keys()==words.keys())
    groups=[[] for _ in range(min(jobs,len(records)))]
    for i,(count,_) in sorted(records.items(),key=lambda row:-row[1][0]):
        g=min(groups,key=lambda group:sum(records[j][0] for j in group))
        g.append(i)
    with tempfile.TemporaryDirectory() as tmp:
        tmp=Path(tmp)
        program=tmp/'replay'
        subprocess.run([os.environ.get('CXX','g++'),'-O3','-march=native','-std=c++20',str(HERE/'replay.cpp'),'-o',str(program)],check=True)
        def run(k):
            ids=groups[k]
            wordfile=tmp/f'words{k}'
            wordfile.write_text(''.join(f'{i} {words[i]}\n'for i in ids))
            proof=tmp/f'tree{k}.bin'
            proof.write_bytes(f'{len(ids)}\n'.encode()+b''.join(records[i][1] for i in ids))
            rows=subprocess.check_output([program,wordfile,proof],text=True).splitlines()
            n=sum(records[i][0] for i in ids)
            require(len(rows)==n+1 and rows[-1]==f'trees {len(ids)} leaves {n}')
            for row in rows[:-1]:
                fields=row.split()
                require(len(fields)==6 and int(fields[2])*10**7>CUTOFF*2**42)
                print(row,flush=True)
            return n

        with ThreadPoolExecutor(max_workers=len(groups)) as pool:
            n=sum(pool.map(run,range(len(groups))))
    print(f'{n} leaves passed. Excluded high IDs',*sorted(words),flush=True)
    return words


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check-words-only',action='store_true',help='Assume the arithmetic already passed and only check the word matches')
    parser.add_argument('--jobs',type=int,default=1)
    args=parser.parse_args()
    if args.check_words_only:print("Matched high IDs",*sorted(covered()))
    else: replay(args.jobs)
