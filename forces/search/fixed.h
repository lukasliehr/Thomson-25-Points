struct Force {
 double P[300][9]{},amp=0;
 void fill(Row coef[],const Vec& v){
   for(int e=0;e<300;e++)for(int l=0;l<9;l++)coef[e][L+l]=P[e][l]*amp;
 }
 void gradient(const Row gr[],const Vec& v,Vec& g){for(int i=DW;i<D;i++)g[i]=0;}
};
