#define WIDE
#include "../fast/verify.h"
static rig::Table T;
int main(int argc,char **argv){
    using namespace rig;
    require(argc==4);
    int64 target=stoll(argv[3]);
    require(0<target&&target<=2438127603LL);
    T.read(argv[1]);
    ifstream f(argv[2],ios::binary);
    require(bool(f));
    int n=0;
    while(f.peek()!=EOF){
        int id;uint32_t size;
        require(bool(f.read((char*)&id,sizeof id)));
        require(bool(f.read((char*)&size,4))&&size==162);
        string word(size,'?');
        require(bool(f.read(word.data(),size)));
        Witness w;
        require(bool(f.read((char*)&w,sizeof w)));
        Graph g;require(g.parse(word));
        int64 b=bound(T,g,w);
        require(__int128(b)*10000000>__int128(target)*D);
        cout<<id<<" "<<b<<'\n';
        n++;
    }
    require(f.eof()&&n>0);
}
