"""Export the independent replay and its mathematical notes, without search states.

Run on the proof host. A scratch directory for the two packed earlier
shell files can be supplied, or they will be prepared temporarily.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import zipfile

ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT))
from compact.archive import keep as core


def keep(p):
    a=p.parts[0]
    key=p.as_posix()
    if key in ('wide/certificates/0_1.xz','wide/certificates/1_1.xz'):return False
    if a=='bridge':
        if key in ('bridge/left.txt','bridge/shards.py','bridge/fours/local13002487.xz'):return True
        b=p.parts[1]
        if b in ('speed','cover','shells','evidence'):return True
        if b=='geometry':return p.suffix=='.md'
        if b=='stress':return p.name in ('verify.cpp','check.py','README.md','slab59_885.xz','slab60_880.xz')
        if b=='enlarge':return p.name in ('verify.py','gram.py','symmetry.py','assemble.cpp','cartesian.cpp','README.md') or p.suffix=='.npy'
        if b=='weak':return len(p.parts)>3 or p.name in ('build.py','codec.py','limits.py','order.h','proof.py','outer.py','README.md','OUTER.md','reuse.py')
        if b=='angfast':return p.name in ('archive.py','packet.py','check.py','subtree.py','cutoffs.py','fold.py','README.md','verify.cpp')
        return p.suffix=='.md'
    if a=='finish':
        return len(p.parts)>2 or p.name in ('cover.py','earlier.py','check.py','trim.py','ledger.csv','left.txt','direct.sh','README.md')
    if a=='wide':return len(p.parts)==2 or p.parts[1]=='certificates'
    if a=='refined':return p.name=='left.txt' or p.name.startswith('extra') or p.suffix=='.md'
    if a=='closing':return p.suffix in ('.md','.xz') and len(p.parts)==2
    if a=='lens':return p.name in ('check.py','union.py','gram.py') or p.suffix=='.md'
    if a=='compact':return False
    return core(p)


def files(packed):
    for row in (ROOT/'SHA256SUMS').read_text().splitlines():
        sha,name=row.split('  ',1)
        p=Path(name)
        if keep(p):yield p,ROOT/p,sha
    for k in ('0_1.xz','1_1.xz'):
        yield Path('bridge/cover/packed')/k,packed/k,None
    yield Path('README.md'),ROOT/'finish/STANDALONE.md',None


def build(dest,packed,folder):
    if dest.exists():raise FileExistsError(dest)
    if folder:dest.mkdir()
    else:z=zipfile.ZipFile(dest,'x',allowZip64=True)
    checks=[]
    def save(p,data):
        if folder:
            path=dest/p
            path.parent.mkdir(parents=True,exist_ok=True)
            path.write_bytes(data)
        else:
            info=zipfile.ZipInfo('Thomson25/'+p.as_posix())
            mode=zipfile.ZIP_STORED if len(data)>1024*1024 else zipfile.ZIP_DEFLATED
            z.writestr(info,data,compress_type=mode)
    try:
        for p,src,expected in sorted(files(packed),key=lambda entry:str(entry[0])):
            data=src.read_bytes()
            sha=hashlib.sha256(data).hexdigest()
            if expected is not None and sha!=expected:raise ValueError(f'checksum {p}')
            checks.append(sha+'  '+p.as_posix()+'\n')
            save(p,data)
        save(Path('SHA256SUMS'),''.join(checks).encode())
    finally:
        if not folder:z.close()
    print('Exported',len(checks),'inputs to',dest,flush=True)


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('destination',type=Path)
    parser.add_argument('--packed',type=Path)
    parser.add_argument('--directory',action='store_true')
    args=parser.parse_args()
    with TemporaryDirectory() as tmp:
        source=args.packed
        if source is None:
            source=Path(tmp)/'selected'
            subprocess.run([sys.executable,'-B',ROOT/'bridge/cover/pack.py',source],check=True)
        build(args.destination,source,args.directory)


if __name__=='__main__':main()
