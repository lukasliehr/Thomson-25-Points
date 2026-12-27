// Verify each distinct local comparison once, independently of label search.
#include "../consistency/proof.h"
#include <thread>
#include <atomic>

using cert::Z;
using cert::I;
constexpr int ORDER=13;
constexpr Z unit=cert::U;

int number() {
    int t; cert::check(bool(cin>>t)); return t;
}
int main() {
    int n=number(),jobs=number(),tol=number();
    cert::check(2<=n && n<=9 && 1<=jobs && jobs<=16 && 1<=tol && tol<=300);
    int m=n*(n+1)/2;
    auto edge=[](int a,int b){ return max(a,b)*(max(a,b)+1)/2+min(a,b); };
    vector<array<I,ORDER>> Y(n);
    for(auto &row:Y)for(auto &a:row)a=curve::read(number());
    vector<I> lambda(n);
    for(auto &x:lambda)x=curve::read(number());
    using rates=array<int32_t,curve::count>;
    vector<rates> pressure(m),transfer(m*m);
    for(auto &a:pressure)for(int j=0;j<15;j++){
        a[j]=number(); cert::check(curve::read(a[j]).a>=0);
    }
    for(auto &a:transfer)for(int j=15;j<curve::count;j++){
        a[j]=number();curve::read(a[j]);
    }
    int rows=number();
    cert::check(0<rows && rows<=100000);
    vector<array<int,3>> corner(rows);
    for(auto &r:corner)for(int &x:r){
        x=number(); cert::check(x>=0&&x<n*n);
    }
    string z; cert::check(!(cin>>z));
    vector<cert::Poly> H(m);
    for(int i=0;i<n;i++){
        I v=cert::twopi()*lambda[i];
        for(int l=0;l<ORDER;l++)v=v-sq(Y[i][l])/2;
        cout<<v.a<<' ';
        for(int j=0;j<=i;j++)for(int l=0;l<ORDER;l++)
            H[edge(i,j)].h[l]=Y[i][l]*Y[j][l];
    }
    cout<<'\n';
    Z epsilon=(tol*unit)/1000000;
    cert::Proof pair;
    for(int e=0;e<m;e++){
        for(int lo:{925,1200,1500})
            cout<<-pair.nonedge(pair.pool({lo,2000}),H[e],epsilon/250)<<' ';
        cout<<'\n';
    }
    vector<Z> fees(rows);
    atomic<int> next{0};
    atomic<uint64_t> count{0};
    auto work=[&](){
        curve::Verifier verifier;
        auto& root=verifier.orig.pool({580,1175});
        cert::Dyad *d[3]={&root,&root,&root};
        for(;;){
            int r=next.fetch_add(1);
            if(r>=rows)break;
            auto p=corner[r];
            const cert::Poly *h[3];
            curve::Rates cost[3];
            for(int j=0;j<3;j++){
                int a=p[j]/n,b=p[j]%n,u=p[(j+1)%3]/n,v=p[(j+2)%3]/n;
                int e=edge(u,v),k=e*m+edge(a,b);
                rates z=pressure[e];
                copy(transfer[k].begin()+15,transfer[k].end(),z.begin()+15);
                cost[j].setup(z.data(),lambda[u]+lambda[v],(a>b)-(a<b));
                h[j]=&H[e];
            }
            fees[r]=-verifier.face(d,h,cost,epsilon,true);
        }
        count+=verifier.orig.visits;
    };
    vector<thread> workers;
    for(int i=1;i<jobs;i++)workers.emplace_back(work);
    work();
    for(auto &t:workers)t.join();
    for(Z x:fees)cout<<x<<'\n';
    cout<<count<<' '<<pair.univ<<'\n';
}
