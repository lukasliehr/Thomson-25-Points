#pragma once
#include "../consistency/fit.h"
#include <iomanip>
#include <filesystem>
inline void append_cap(Grid& g,int n) {
    double start=asin(.5838/1.214),step=(M_PI-3*start)/n;
    int first=g.side.size();
    if(first+n>=150)abort();
    for(int i=0;i<=n;i++)g.side.push_back(1.214*sin(start+step*i));
    for(int i=0;i<=n;i++)for(int j=0;j<=n-i;j++){
        int k=n-i-j;
        double a=g.side[first+i],b=g.side[first+j],c=g.side[first+k];
        if(max({a,b,c})>1.175)continue;
        int cell=0;for(double z:{a,b,c})cell=7*cell+clamp(int(10*z-5.3),0,6);
        g.map.push_back({first+i,first+j,first+k,cell});
        g.knots.push_back({a,b,c});
        g.angle.push_back({asin((b*b+c*c-a*a)/(b*c*sqrt(4-a*a))),asin((a*a+c*c-b*b)/(a*c*sqrt(4-b*b))),asin((b*b+a*a-c*c)/(b*a*sqrt(4-c*c)))});
    }
}
inline void prepare(){
  medium.make(20);append_cap(medium,70);
  valid.make(10);append_cap(valid,84);
}
inline Params load(const string& path) {
    Params out;
    ifstream f(path,ios::binary);
    if(!f.read((char*)&out,sizeof out) || f.peek()!=EOF)abort();
    return out;
}
inline void setup(const string& word) {
    if(!py.G.parse(word))abort();
    py.init(.4);py.reset();py.grids();py.table=tables;py.nf=1;
}
inline void constraints(const string& dir,string name) {
  while(name.back()!='_'){
    int which=name.back()-'0';name.pop_back();
    ifstream f(dir+"/"+name+".node");
    string s;int e,t;
    if(!(f>>s>>e>>t) || s!="S")abort();
    if(which)py.bounds[e].a=max(py.bounds[e].a,t*.001);
    else py.bounds[e].b=min(py.bounds[e].b,t*.001);
  }
}
