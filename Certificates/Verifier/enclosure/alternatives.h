// Extra split proposals based on the range of nearly active lengths in either face.
vector<Cut> extras(const vector<Cut>& old){
    auto &g=medium;
    int ns=g.side.size();
    double mx[69][2][150];
    fill_n(&mx[0][0][0],69*2*150,-1e10);
    for(int f=0;f<F;f++){
     auto &fac=py.G.face[f];
     double q[3][150],m[3][150];
     for(int j=0;j<3;j++){
       int e=fac.e[j];
       auto &w=py.par.m[e]; auto &x=py.coef[e];
       for(int i=0;i<ns;i++){
          double r=g.side[i];
          Sample y(r);double v=y.p[L];
          for(int l=0;l<L;l++)v+=x[l]*y.p[l];
          double t=r-.75, a=t*(w[3+K]+t*w[4+K]);
          double h=py.par.lam[fac.i[(j+1)%3]]+py.par.lam[fac.i[(j+2)%3]]+w[0]+5*w[1]*max(0.,r-.83)+5*w[2]*max(0.,r-1.);
          for(int k=0;k<K;k++){
             double u=max(0.,1.-abs((r-.60)*20-k));
             a+=u*w[MC+k]; h+=u*w[3+k];
          }
          m[j][i]=h; q[j][i]=.5*v+fac.sign[j]*a;
          if(r<py.bounds[e].a-1e-8||r>py.bounds[e].b+1e-8)q[j][i]=-1e10;
       }
     }
     double* z[3];for(int j=0;j<3;j++)z[j]=mx[fac.e[j]][fac.sign[j]>0];
     for(int i=0;i<(int)g.knots.size();i++){
       auto [a,b,c,cell]=g.map[i];auto [u,v,w]=g.angle[i];
       double t=q[0][a]+q[1][b]+q[2][c]+u*m[0][a]+v*m[1][b]+w*m[2][c];
       z[0][a]=max(z[0][a],t);z[1][b]=max(z[1][b],t);z[2][c]=max(z[2][c],t);
     }
    }
    vector<Cut> plus;
    for(int e=0;e<69;e++){
        auto [l,h]=py.bounds[e];if(h-l<.27)continue;
        double low=2,high=0,avg=0,ss=0,s=0;
        for(int w=0;w<2;w++){
            double best=*max_element(mx[e][w],mx[e][w]+ns);
            for(int j=0;j<ns;j++){
                double gap=best-mx[e][w][j];
                if(gap<.00028){
                    double x=g.side[j],v=1/(1+gap*25000);
                    low=min(x,low);high=max(high,x);avg+=v*x;ss+=v*x*x;s+=v;
                }
            }
        }
        if(!(s>0&&high>low+.075))continue;
        int t=10*int(round(50*(low+high)));
        if(t<=1000*l+40||t>=1000*h-40)continue;
        double spread=sqrt(max(0.,ss/s-pow(avg/s,2)));
        plus.push_back({e,t,high-low+2*spread});
    }
    sort(plus.begin(),plus.end(),[](auto a,auto b){return a.merit>b.merit;});
    vector<Cut> all;
    for(int i=0;i<69;i++){
        if(i<(int)plus.size())all.push_back(plus[i]);
        if(i<(int)old.size()){
            bool seen=false;for(auto q:all)if(q.e==old[i].e&&abs(q.bound-old[i].bound)<25)seen=true;
            if(!seen)all.push_back(old[i]);
        }
    }
    return all;
}
