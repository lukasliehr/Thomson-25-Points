"""Generate the ordered annulus verifier from the earlier cover, without changing its source."""
from pathlib import Path
import subprocess
import sys
HERE=Path(__file__).resolve().parent
def source():
    s=(HERE.parent/'cover/cover.cpp').read_text()
    def sub(a,b):
        nonlocal s
        assert s.count(a)==1,a
        s=s.replace(a,b)
    sub('radius<.6 ', 'radius<.65 ')
    sub('constexpr double pad=2e-8;', 'constexpr double pad=2.e-8;')
    sub('    if(normal<M) for(auto& site:sites)', '    if(M>maxp || M!=normal) return 7;\n    if(normal<M) for(auto& site:sites)')
    sub('static Affine bound(', (HERE/'order.h').read_text()+'\nstatic Affine bound(')
    sub('        a.v-=.5*r2+r3+r4;', '''        d-=.5*r2+r3+r4;''')
    sub('    std::fclose(f);','    std::fclose(f);make_scores();')
    a=s.index('    int ntest=')
    b=s.index('    if(mx<width || depth',a)
    s=s[:a]+'''    int recent_ids[3]={recent[0],recent[1],recent[2]};
    Affine strongest{};
    int ranked[10]={};
    int candidates=depth<22?0:depth<28?2:depth<36?3:6;
    candidates=std::min(candidates,count);
    int base=depth<21?2:4;
    int tail=mx<width?count:0;
    bool seen[maxp]={};
    Affine bundle=ball;
    double bundle_lo=minbox(bundle);
    int passes=0;
    for(int m=-1;m<base+3+candidates+tail;++m) {
        if(m==base+3&&candidates)order(z,ranked,candidates);
        int j=m<0?hint:m<base?m:m<base+3?recent_ids[m-base]:
              m<base+3+candidates?ranked[m-base-3]:m-base-3-candidates;
        if(j<0||j>=count||seen[j])continue;
        seen[j]=true;
        Vec cost;
        Affine a=bound(ps[j],z,cost); st.tests++;
        double lo=minbox(a);
        if(lo>pad) {st.done++;st.used[j]++;remember(j);return true;}
        if((a.v>0 && (combine(a,ball)||(near>=0&&combine(a,border)))) ||
           (top>-1e200 && combine(a,strongest)) ||
           (passes<12 && boost(bundle,bundle_lo,a))) {
            st.blended++;st.used[j]++;remember(j);return true;
        }
        ++passes;
        if(lo>bundle_lo){bundle_lo=lo;bundle=a;}
        if(lo>top){top=lo;strongest=a;next=j;costs=cost;}
    }
''' +s[b:]
    return s
def compile_to(dest):
    dest=Path(dest)
    path=dest.with_suffix('.cpp')
    path.write_text(source())
    subprocess.run(['g++','-std=c++20','-O3','-march=native','-mprefer-vector-width=512','-fno-fast-math','-ffp-contract=off','-pthread',path,'-o',dest],check=True)

if __name__=='__main__':
    compile_to(sys.argv[1])
