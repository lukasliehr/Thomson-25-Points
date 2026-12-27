"""Pack or replay a conditional binary cover on a warm test box.

The root is a restricted domain. Each internal node gives the exact edge cut.
Every terminal box is reconstructed by the checker, independent of the fit.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction
import argparse, json, lzma, subprocess

from packet import packet, input_data, U, SCALE, require
from bridge.angfast.check import fast_build


def box(parts, e, cut, side):
    require(type(e) is int and type(cut) is int and 0<=e<69,'edge')
    require(parts[2*e]<cut<parts[2*e+1],'strict interior cut')
    child=parts.copy()
    child[2*e+1-side]=cut
    return child


def propose(prefix,tag,eps):
    """Build a proposal by cutting back to the earliest successful refit."""
    base=Path(str(prefix)+'.tree')
    new=Path(str(prefix)+'.'+tag)
    label=int(prefix.name.split('_')[0])
    def from_node(key):
        if (new/(key+'.raw')).exists():
            active=new
        else:
            tree=new if (new/(key+'.node')).exists() else base
            t=(tree/(key+'.node')).read_text().split()
            if t[0]=='S':return [int(t[1]),int(t[2]),from_node(key+'0'),from_node(key+'1')]
            require(t[0] in ("L","B"))
            active=base
        data=packet(prefix,active/key,label,eps)
        for k in ['map','box','references']:data.pop(k)
        if not any(any(row) for row in data['diagonals']):del data['diagonals']
        if not data['angular']:
            del data['knots'],data['angular']
        return data
    from packet import references
    bounds=list(map(int,Path(str(prefix)+'.domain').read_text().split()[1:139]))
    return dict(map=label,box=bounds,references=references(label),root=from_node('r'))


def inputs(data):
    def descend(node,domain,key):
        if isinstance(node,list):
            e,t,l,r=node
            yield from descend(l,box(domain,e,t,0),key+'0')
            yield from descend(r,box(domain,e,t,1),key+'1')
        else:
            require(type(node) is dict)
            d=dict(node,map=data['map'],references=data['references'],box=domain)
            d.setdefault('diagonals',[[0]*21]*69)
            d.setdefault('knots',[0]*69)
            d.setdefault('angular',[])
            yield key,input_data(d)
    yield from descend(data['root'],data['box'],'r')


def verify(exe,data):
    rows=list(inputs(data))
    result=subprocess.run([exe],input=''.join(text for _,text in rows),text=True,capture_output=True,check=True)
    records=[]
    for (key,_),out,log in zip(rows,result.stdout.splitlines(),result.stderr.splitlines(),strict=True):
        m,faces,non,charge=map(int,out.split())
        n,upper,eps=map(int,log.split())
        require(m==n and m<=upper,'sample check')
        if not Fraction(m,SCALE)>U:print('open',key,m,flush=True)
        records.append((m,key,faces,non))
    m,key,_,_=min(records)
    print('map',data['map'],'leaves',len(rows),'smallest numerator',m,'at',key,
          'margin',float(Fraction(m,SCALE)-U),'visits',sum(t[2]for t in records),flush=True)
    require(Fraction(m,SCALE)>U,'one or more leaves open')
    return records


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('paths',nargs='+',type=Path,help='compressed tree, or source prefix if --pack is given')
    p.add_argument('--pack',metavar='TAG',help='postprocessing output such as pruned or control')
    p.add_argument('--eps',type=int,default=3)
    args=p.parse_args()
    with TemporaryDirectory() as work:
        exe=fast_build(Path(work))
        for file in args.paths:
            if args.pack:
                data=propose(file,args.pack,args.eps)
                file=Path(str(file)+'.'+args.pack+'.xz')
                file.write_bytes(lzma.compress(json.dumps(data,separators=(',',':')).encode()))
            print(file,flush=True)
            verify(exe,json.loads(lzma.decompress(file.read_bytes())))
