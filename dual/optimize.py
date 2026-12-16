"""Optional sampled fan optimizer for the high-branch 59 and 60 cases."""
from pathlib import Path
from tempfile import TemporaryDirectory
import argparse,lzma,subprocess,os
HERE=Path(__file__).resolve().parent
if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--index',type=int,choices=[59,60])
    args=parser.parse_args()
    words=dict(s.split() for s in (HERE.parent/'enclosure/left.txt').read_text().splitlines())
    with TemporaryDirectory(dir=HERE) as tmp:
        tmp=Path(tmp)
        for folder in ('seeds','role','combined'):(tmp/folder).mkdir()
        data=lzma.decompress((HERE/'seeds.xz').read_bytes())
        if len(data)!=2*7226*8:raise ValueError('bad seed length')
        rows=''
        for j,i in enumerate((59,60)):
            (tmp/'seeds'/str(i)).write_bytes(data[j*7226*8:(j+1)*7226*8])
            if not args.index or i==args.index:rows+=f'{i} {words[str(i)]}\n'
        for stage,source,target,steps,rounds in [('role','seeds','role',120,18),('active2','role','combined',110,17)]:
            p=tmp/'opt'
            subprocess.run([os.environ.get("CXX","g++"),"-std=c++20","-Ofast","-march=native","-mprefer-vector-width=512",str(HERE/(stage+'.cpp')),"-o",p],check=True)
            out=subprocess.run([p,tmp/source,tmp/target,str(steps),str(rounds),'20'],check=True,text=True,capture_output=True,input=rows)
            print(stage,out.stdout,end='',flush=True)
