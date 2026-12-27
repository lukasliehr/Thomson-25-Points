/* Compile as a plantri 5.8 plugin and use -c4 25. Intended for sizing the search. */
#define FILTER(x,y,z) (connec == 4 && n25cuts())
#define SUMMARY n25report
static long long levels[5], hist[26];
static unsigned M25[25];
#define BIT25(x) (1u << (x))
#define EACH25(i,m) for(unsigned left_##i=(m), i;left_##i && ((i=__builtin_ctz(left_##i)),1);left_##i&=left_##i-1)
static int n25cuts(void) {
    if(nv!=25) abort();
    ++levels[0];
    unsigned v4=0;
    for(int i=0;i<25;++i){
        if(degree[i]>8) return 0;
        if(degree[i]==4) v4|=BIT25(i);
    }
    ++levels[1];
    EACH25(i,v4){
        EDGE *start=firstedge[i],*p=start;
        do{if(degree[p->end]==4)return 0; p=p->next;}while(p!=start);
    }
    ++levels[2];
    for(int i=0;i<25;++i){
        EDGE *start=firstedge[i],*p=start;
        unsigned a=0;
        do{a|=BIT25(p->end);p=p->next;}while(p!=start);
        M25[i]=a;
    }
    const unsigned all=BIT25(25)-1;
    for(int i=0;i<25;++i){
        EACH25(j,all & ~M25[i] & -(BIT25(i+1))){
            unsigned cm=M25[i]&M25[j];
            if(!(cm&(cm-1)))continue;
            EACH25(k,cm){
                unsigned bad=cm & ~M25[k] & -(BIT25(k+1));
                EACH25(l,bad){
                    if(!(cm&M25[k]&M25[l]&v4))return 0;
                }
            }
        }
    }
    ++levels[3];
    for(int a=0;a<25;++a){
        unsigned up=all&-BIT25(a+1);
        EACH25(b,M25[a]&up){
            EACH25(c,M25[b]&~M25[a]&up){
                EACH25(d,M25[c]&~(M25[b]|M25[a])&up){
                    EACH25(e,M25[d]&M25[a]&~(M25[b]|M25[c])&-BIT25(b+1)){
                        unsigned rest=all & ~(BIT25(a)|BIT25(b)|BIT25(c)|BIT25(d)|BIT25(e));
                        unsigned comp=rest&-rest, todo=comp;
                        while(todo){
                            int i=__builtin_ctz(todo);
                            todo&=todo-1;
                            unsigned reach=M25[i]&rest&~comp;
                            todo|=reach;
                            comp|=reach;
                        }
                        int n=__builtin_popcount(comp);
                        if(n>=5 && n<=15)return 0;
                    }
                }
            }
        }
    }
    ++levels[4];++hist[__builtin_popcount(v4)];
    return 1;
}
static void n25report(void){
    fprintf(stderr,"stages");
    for(int i=0;i<5;i++)fprintf(stderr," %lld",levels[i]);
    fprintf(stderr,"\nby-degree4");
    for(int i=0;i<26;i++) if(hist[i])fprintf(stderr," %d=%lld",i,hist[i]);
    fprintf(stderr,"\n");
}
