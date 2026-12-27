/* Extra generation tests for plantri 5.8, -c4 25. For the subclass with at least one degree four. */
static int n25_possible(void)
{
    if(nv<20)return 1;
    int k=25-nv;
    int n4=0,ex=0;
    for(int i=0;i<nv;++i){
        n4+=degree[i]==4;ex+=degree[i]>8?degree[i]-8:0;
    }
    if(ex>k-1 || n4>7+2*k-1)return 0;
    if(k<=3 && n4>2*k){
        unsigned int used=0;int left=2*k;
        for(int i=0;i<nv;++i)if(degree[i]==4 && !(used&(1u<<i))){
            EDGE *p=firstedge[i];
            for(int j=0;j<4;j++,p=p->next)if(degree[p->end]==4 && !(used&(1u<<p->end))){
                used|=(1u<<i)|(1u<<p->end);
                if(--left<0)return 0;
                break;
            }
        }
    }
    return 1;
}
static void find_extensions_min4(int,int,EDGE*[],int*,EDGE*[],int*,EDGE*[],int*,EDGE*);
static void find_extensions_min4_four(int,EDGE*[],int*,EDGE*);
static void extensions25(int nbtot,int nbop,EDGE *a[],int *na,EDGE *b[],int *nb,EDGE *c[],int *nc,EDGE *last){
    *na=*nb=*nc=0;
    if(nv<24){
        find_extensions_min4(nbtot,nbop,a,na,b,nb,c,nc,last);
        if(nv<21)return;
        int k=25-nv;
        int n4=0,ex=0;
        for(int i=0;i<nv;++i){n4+=degree[i]==4;ex+=degree[i]>8?degree[i]-8:0;}
        if(nv==23&&n4>4)*nb=0;
        int m=0;
        for(int i=0;i<*na;i++){
            EDGE *p=a[i];
            int y=degree[p->prev->end],w=degree[p->next->end];
            int ne=ex+(y>=8)+(w>=8),n=n4+1-(y==4)-(w==4);
            if(ne>k-2||n>7+2*(k-1)-1)continue;
            if(nv==23&&ne)continue;
            a[m++]=p;
        }
        *na=m;
        return;
    }
    /* Every surviving target has an independent four. Only a final four operation can generate it canonically. */
    unsigned int bad[48];int nbad=0,n4=0;
    for(int i=0;i<24;i++)if(degree[i]==4){
        n4++;
        EDGE *t=firstedge[i];
        for(int j=0;j<4;j++,t=t->next)
            if(t->end>i && degree[t->end]==4)
                bad[nbad++]=(1u<<i)|(1u<<t->end);
    }
    find_extensions_min4_four(nbtot,a,na,last);
    int m=0;
    for(int i=0;i<*na;i++){
        EDGE *p=a[i];
        int x=degree[p->start],z=degree[p->end],y=degree[p->prev->end],w=degree[p->next->end];
        if(x==4||z==4||y>=8||w>=8||n4+1-(y==4)-(w==4)>7||x+z+y+w<20)continue;
        if((x>z?x:z)<(y>w?y:w)+1)continue;
        unsigned heal=(1u<<p->prev->end)|(1u<<p->next->end);
        int j=0;while(j<nbad&&(bad[j]&heal))++j;
        if(j==nbad)a[m++]=p;
    }
    *na=m;
}
#define PRE_FILTER_MIN4 n25_possible()
#define FIND_EXTENSIONS_MIN4 extensions25
