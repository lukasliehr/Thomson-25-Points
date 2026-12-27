/* Canonical code of an unoriented embedded triangulation. For audits only.
   Try all root darts and both senses. BFS start dart is prescribed by discovery. */
#include <iostream>
#include <string>
#include <array>
#include <vector>
#include <algorithm>
#include <cstring>
#include <cstdlib>
using namespace std;
int main(){
    string n,s;
    while(cin>>n>>s){
        int a[25][25],pos[25][25],d[25],i=0,z=0;
        for(char x:s){
            if(i>=25)abort();
            if(x==','){d[i++]=z;z=0;}
            else if(x>='a'&&x<='y'&&z<25){pos[i][x-'a']=z;a[i][z++]=x-'a';}
            else abort();
        }
        if(i!=24)abort();d[i]=z;
        int n4=count(d,d+25,4); if(n4>7||!n4)continue;
        string best(163,'z');
        for(int v=0;v<25;v++)if(d[v]==4)for(int start=0;start<4;start++)
          for(int sign: {1,-1}){
             int id[25]={},old[25]={v},k0[25]={start},t=1;
             id[v]=1;
             string key;key.reserve(163);bool tied=true,ok=true;
             for(int q=0;q<25&&ok;q++){
                 if(q>=t)abort();
                 int u=old[q],k=k0[q];
                 for(int r=0;r<=d[u];r++){
                    char x=',';
                    if(r<d[u]){
                        int w=a[u][k];
                        if(!id[w]){old[t]=w;k0[t]=pos[w][u];id[w]=++t;}
                        x='a'-1+id[w];k+=sign;if(k<0)k+=d[u];if(k==d[u])k=0;
                    }
                    if(tied){if(x>best[key.size()]){ok=false;break;} if(x<best[key.size()])tied=false;}
                    key.push_back(x);
                 }
             }
             if(ok)best=key;
          }
        cout<<best<<'\n';
    }
}
