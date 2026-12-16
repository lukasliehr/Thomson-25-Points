/* Table-based exclusions for the Delaunay triangulation hypotheses.
   Every exit that uses a trial assignment recomputes its score as an exact integer. */
#include "../bulk/labels.cpp"
#include "prices.h"
static Table table25[table_count];
static const int initial[][5]={
   {0,0,1,2,2}, {0,1,1,2,2}, {1,1,1,1,1}, {0,0,1,1,2}, {1,1,2,2,2}
};
static int64_t rejected25[table_count][7],total25;
extern "C" void price_init(void) {
    for(int t=0;t<table_count;t++)table25[t].init(3,data25[t]);
}
static int judge(Graph &g){
    ++total25;
    for(int i=0;i<25;i++)g.lab[i]=initial[0][g.D[i]-4];
    if(g.eval(table25[0])>0){++rejected25[0][0];return 1;}
    g.preprocess(table25[0]);
    for(int k=0;k<5;k++){
        for(int t=0;t<table_count;t++){
            auto &a=table25[t];
            for(int i=0;i<25;i++)g.lab[i]=initial[k][g.D[i]-4];
            cost q=g.improve(a,7*k);
            if(q>0){
                if(g.eval(a)!=q)abort();
                ++rejected25[t][1+k];
                return 1;
            }
        }
    }
    return 0;
}
extern "C" int exclude_existing(const char *text){
    Graph g;
    if(!g.read(text))abort();
    return judge(g);
}
extern "C" void price_report(void){
    int64_t n=total25;
    fprintf(stderr,"scored %lld\n",(long long)total25);
    for(int t=0;t<table_count;t++){
        fprintf(stderr,"table%d",t+1);
        for(int i=0;i<6;i++) {
            fprintf(stderr," %lld",(long long)rejected25[t][i]);
            n-=rejected25[t][i];
        }
        fputc('\n',stderr);
    }
    fprintf(stderr,"open %lld\n",(long long)n);
}
#ifdef PRICE_PILOT
int main(int argc,char **argv){
    price_init();
    string key,word;int nr=-1;
    while(cin>>key>>word){
        ++nr;
        Graph g;
        if(!g.read(word))continue;
        if(!judge(g))cout<<nr<<" "<<word<<'\n';
    }
    if(!cin.eof())abort();
    price_report();
    return 0;
}
#endif
