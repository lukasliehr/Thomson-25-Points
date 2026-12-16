#include <cstring>
// Discovery driver only. The proof checker does not use this solver.
int main(int argc,char**argv){
    if(argc!=4) return 2;
    string dir=string(argv[1])+"/";
    int mode=atoi(argv[2]), step=atoi(argv[3]);
    int it=mode==1?180:mode==2?160:step==20?230:190;
    coarse.make(mode==1?42:mode==2?50:40);
    medium.make(mode==0?25:26);
    valid.make(step);
    string word,tag,infile,price,output;int idx,e,hi;double amp;
    while(cin>>idx>>word>>infile>>price>>output>>e>>hi>>amp){
        if(!py.G.parse(word))abort();
        py.init();fill_n(py.x.begin()+DW,N*N,0.);py.reset();py.grids();
        py.table=tables;py.nf=1;py.evals=0;
        Params p;
        if(!ifstream(dir+infile,ios::binary).read((char*)&p,sizeof p))abort();
        py.loadparams(p);
        py.force.amp=amp;
        if(amp!=0 && !ifstream(dir+price,ios::binary).read((char*)py.force.P,sizeof py.force.P))abort();
        py.bounds[e].b=hi*.001;
        for(int j=0;j<6;j++){
            auto& g=j<2?coarse:j<4?medium:valid;
            py.rescore(g,j*16,16);
            py.fit(mode==0?.000012*pow(.4,j):.000002*pow(.5,j),it);
        }
        if(mode!=2){
            py.samples=0;memset(py.moments,0,sizeof py.moments);
            py.collect=true;
            py.fit(.00000012,(mode==0?2:3)*it);
            py.collect=false;
            for(auto& row:py.moments)for(auto& x:row)x/=py.samples;
            ofstream(dir+output+".mom",ios::binary).write((char*)py.moments,sizeof py.moments);
        }
        double s=py.rescore(valid,-1,1);
        ofstream(dir+output+".fit",ios::binary).write((char*)&py.par,sizeof py.par);
        cout<<idx<<" "<<mode<<" "<<e<<" "<<hi<<" "<<amp<<" "<<s<<endl;
    }
}
