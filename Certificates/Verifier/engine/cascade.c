/* Plugin for plantri 5.8. Invoke separately for -c4 with a four and -c5. */
#ifndef STOCK
#include "early.h"
#endif
#include "../census/cuts.c"
#undef FILTER
#undef SUMMARY
extern void price_init(void);
extern void price_report(void);
extern int exclude_existing(const char*);
static int screen25(void){
    if(nv!=25)abort();
    if(!n25cuts())return 0;
    int fours=0;
    char word[164]; int j=0;
    for(int i=0;i<25;i++){
        fours+=degree[i]==4;
        if(i)word[j++]=',';
        EDGE *start=firstedge[i],*e=start;
        do{
            if(j>=163)abort();
            word[j++]='a'+e->end;
            e=e->next;
        }while(e!=start);
    }
    if(j!=162)abort();
    word[j]=0;
    if(fours>7)return 0;
    if(minconnec==4 && !fours)return 0;
    if(minconnec==5 && fours)abort();
    return !exclude_existing(word);
}
#ifndef SPLIT25
#define SPLIT25 16
#endif
#define PLUGIN_INIT do{price_init(); splithint=SPLIT25;}while(0)
#define FILTER(x,y,z) (connec>=4 && screen25())
#define SUMMARY() do{n25report();price_report();}while(0)
