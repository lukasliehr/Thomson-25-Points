// Fast verifier for one or more packets in the format of bridge/angfast/verify.cpp.
// As in that checker, projection rounding and map coverage are checked externally.
#define SPEED_JOINT
#include "face.h"
#ifdef SPEED_AUDIT
#include "combined_audit.h"
#endif
namespace speed {
using Input=curve::InputData<24>;
constexpr Z scale=cert::U;
static Z scalar(Z lo,Z hi){
    Z x; check(bool(cin>>x) && x>=lo && x<=hi); return x;
}
static Z param(){return scalar(-8*scale,8*scale);}
static Z angle_param(){return scalar(-scale,scale);}
struct Joint {
    Mesh mesh;
    Z read_angles(const Graph& graph){
        Extra &e=mesh.extra;
        int n=int(scalar(0,192));
        for(auto& k:e.knots)k=scalar(0,2*scale)*0x1p-42;
        for(auto& v:e.lines)v.clear();
        Z charge=0;
        for(int l=0;l<n;l++){
            int target=int(scalar(0,F-1));
            Z a[N],b[E],d[E];I cost;
            for(Z& x:a){x=angle_param();cost=cost+cert::twopi()*cert::point(x);}
            for(Z& x:b)x=angle_param();
            for(Z& x:d)x=angle_param();
            for(int t=0;t<F;t++){
                const auto& f=graph.face[t];
                Angular z;
                z.negative=t==target;
                Z u=angle_param(); z.offset=u*0x1p-42;
                cost=cost+cert::point(u);
                bool nonzero=u!=0;
                for(int j=0;j<3;j++){
                    z.s[j]=(a[f.i[(j+1)%3]]+a[f.i[(j+2)%3]])*0x1p-42;
                    z.b[j]=f.sign[j]*b[f.e[j]]*0x1p-42;
                    z.d[j]=f.sign[j]*d[f.e[j]]*0x1p-42;
                    nonzero|=z.s[j]||z.b[j]||z.d[j];
                }
                if(nonzero)e.lines[t].push_back(z);
            }
            charge=cert::guard(cert::Wide(charge)+cost.mag());
        }
        return charge;
    }
    void verify(const string& word){
        Graph g;check(g.parse(word));
        int tol=int(scalar(1,2000));
        cert::Range box[300];
        constexpr int limits[]={0,0,925,1200,1500,1750};
        int index[N][N]{};
        Extra& ex=mesh.extra;
        for(int e=0;e<E;e++){
            int l=int(scalar(580,1174)),h=int(scalar(l+1,1175));
            box[e]={l,h};
        }
        for(int e=E;e<300;e++){
            auto [i,j,d]=g.other[e-E];
            box[e]={limits[min(5,d)],2000};
            index[i][j]=index[j][i]=e;
            ex.opposite[e].clear();
        }
        check(scalar(0,0)==0);
        for(int e=0;e<E;e++){
            vector<int> corners;
            for(const auto& f:g.face)for(int j=0;j<3;j++)if(f.e[j]==e)corners.push_back(f.i[j]);
            check(corners.size()==2);
            int k=index[corners[0]][corners[1]];
            check(k>=E);
            Diagonal h{};
            h.center=param()*0x1p-42;
            h.chord=param()*0x1p-42;
            for(auto& row:h.r)for(auto& x:row)x=param()*0x1p-42;
            I norm;
            for(auto& x:h.c){Z q=param();x=q*0x1p-42;norm=norm+sq(cert::point(q));}
            check(norm.b<=scale);
            for(auto& x:h.shift)x=param()*0x1p-42;
            for(auto& x:h.p)x=scalar(0,8*scale)*0x1p-42;
            h.prepare();
            if(h.active)ex.opposite[k].push_back(e);
            ex.diag[e]=h;
        }
        I constant=cert::point(scalar(-80*scale,80*scale))+I(-4,0);
        I projection[300];
        for(auto& x:projection)x=cert::point(param())+I(-1,1);
        Input w;
        auto raw=[](){return int32_t(scalar(-(Z(2)<<26),Z(2)<<26));};
        for(auto& y:w.y)for(auto& row:y)for(auto& x:row)x=raw();
        for(auto& x:w.lambda)x=raw();
        for(auto& row:w.edge)for(int t=0;t<curve::count;t++){row[t]=raw();check(t>=15||row[t]>=0);}
        Z charge=read_angles(g);
        I total=-constant-cert::point(charge);
        const I two_pi=cert::twopi();
        for(int i=0;i<N;i++){
            total=total+two_pi*curve::read(w.lambda[i]);
            for(auto& y:w.y)for(auto x:y[i])total=total-sq(curve::read(x))/2;
        }
        Harmonics h[300];
#ifdef SPEED_AUDIT
        CombinedAudit audit;
        audit.top=cert::guard(cert::Wide(total.b)+charge);
#endif
        uint64_t intervals=0;
        for(int e=0;e<300;e++){
            auto [i,j,d]=e<E?g.edge[e]:g.other[e-E];
            for(int l=0;l<13;l++){
                cert::Wide t=0;
                for(int p=0;p<24;p++)t+=cert::Wide(w.y[l][i][p])*w.y[l][j][p];
                constexpr int denom=1<<(2*curve::scale-cert::B);
                I z(cert::div_lo(t,denom),-cert::div_lo(-t,denom));
                h[e][l]=exact(z);
#ifdef SPEED_AUDIT
                audit.p[e].h[l]=l?z:z+projection[e];
#endif
            }
            h[e][0]=h[e][0]+exact(projection[e]);
            if(e>=E){
                int arg=0;
                Z v=ceil42(ex.nonedge(e,h[e],box[e].lo,box[e].hi,tol*1.e-6/150,arg,intervals));
#ifdef SPEED_AUDIT
                audit.other(v,e,audit.chord(arg,box[e]),ex);
#endif
                total=total-cert::point(v);
            }
        }
        mesh.nodes=0;
        for(int t=0;t<F;t++){
            auto& f=g.face[t];ex.start(f,t);
            Z v=ceil42(mesh.face(f,h,box,w,tol*1.e-6));
#ifdef SPEED_AUDIT
            check(mesh.sample>-1e89);
            audit.face(v,f,mesh.arg,box,w,ex);
#ifdef N25_SAMPLES
            // Optional discovery hints. Never read on the verification path.
            if(const char* dest=std::getenv("N25_SAMPLES")){
                FILE* out=std::fopen(dest,"a");
                check(out);
                std::fprintf(out,"%d %.16g %.16g %.16g\n",t,mesh.arg[0]/(1000.*Unit),
                             mesh.arg[1]/(1000.*Unit),mesh.arg[2]/(1000.*Unit));
                std::fclose(out);
            }
#endif
#endif
            total=total-cert::point(v);
        }
#ifdef SPEED_AUDIT
        check(total.a<=audit.top);
        cerr<<total.a<<" "<<audit.top<<" "<<tol<<"\n";
#endif
        cout<<total.a<<" "<<mesh.nodes<<" "<<intervals<<" "<<charge<<endl;
    }
};
}
int main(){
    speed::environment();
    static speed::Joint joint;
    string word;
    while(cin>>word)joint.verify(word);
    cert::check(cin.eof());
}
