#include "flow.h"
static long long nlocal,calls,leaves,failures,attempts;
static int deepest,hit;

// All errors remain in an l1 coefficient ball, even after row operations.
static void eliminate(double *q,const double *b,double c){
 double m=q[6]+AB(c)*b[6];
 for(int j=0;j<6;j++){
    m+=0x1p-42*(AB(q[j])+AB(c)*AB(b[j]));
    q[j]-=c*b[j];
 }
 q[6]=(m+0x1p-65)*(1+0x1p-42);
}


#include "centers.h"
#define CGRID 4096
#define CLO 1600
#define CHI 3264
static inline double predict(int k,double x,int j){return k==2?centre2(x,j):k?centre1(x,j):centre0(x,j);}
#define AGRID 4096
#define BGRID 4096
#define ALO (-112)
#define AHI 968
#define BLO (-768)
#define BHI 3840
static const vec radius[3]={{0x1p-11,0x1p-9,0x1p-8,0x1p-8},{0x1.cp-13,0x1.cp-11,0x1p-11,0x1.cp-10},{0x1p-13,0x1p-11,0x1p-10,0x1p-10}};
static const double timebox[3]={0x1p-6,0x1.cp-8,0x1p-8};
static inline int local(Box b, int i,double t,double a){
 int s=b.mid[2]<0?-1:1;
 for(int k=0;k<3;k++){
   int scale=k==2?CGRID:k?BGRID:AGRID;
   double v=k?b.mid[2]:b.mid[0]*s;
   int id=(int)(v*scale+65536.5)-65536;
   if(id<=(k==2?CLO:k?BLO:ALO)||id>=(k==2?CHI:k?BHI:AHI))continue;
   double x=(double)id/scale;
   vec d=radius[k];
   if(AB(v-x)+b.rad[k?2:0]>.5/scale||
      AB(v-x)+b.rad[k?2:0]>d[k?2:0]*.5 ||
      AB(b.mid[1])+b.rad[1]>d[1]*.5 ||
      AB(b.mid[3])+b.rad[3]>d[3]*.5 ||
      AB(k? b.mid[0]-predict(k,x,0):s*b.mid[2]-centre0(x,0))+b.rad[k?0:2]>d[2-(k?2:0)]*.5)continue;
   if(AB((i+t)*DS-(predict(k,x,1)))+a*DS<=.5*timebox[k])return 1;
 }
 return 0;
}
static int chart(int k){
 double worst[4]={0};
 int ids[4]={0};
 int scale=k==2?CGRID:k?BGRID:AGRID;
 for(int id=k==2?CLO:k?BLO:ALO;id<=(k==2?CHI:k?BHI:AHI);id++){
   double w=(double)id/scale;
   Box b={(vec){k?predict(k,w,0):w,0,k?w:centre0(w,0),0},radius[k]};
   double y=(predict(k,w,1))/DS;
   int m=(int)(y+.5);
   double t=y-m,a=timebox[k]/DS;
   if(AB(t)+a>.99)return 1;
   Path x,z;init(&x,b,1);init(&z,b,-1);
   for(int n=0;n<=m;n++)if(!step(&x,b)||!step(&z,b))return 2;
   double r[4][7]={0};
   int rows[4]={0,1,2,3};
   int cols[4]={1,k?0:2,3,4};
   int fx[4]={1,2,k?3:4,k?0:5};
   for(int i=0;i<4;i++){
     int ix=fx[i];
     approw(&x,b,ix,t,a,1,r[i]);
     approw(&z,b,ix,t,a,(ix==1||ix==3||ix==4)?1:-1,r[i]);
   }
   for(int j=0;j<4;j++){
     double best=0;
     int pi=j,u0=cols[j];
     for(int i=j;i<4;i++){
        double g=AB(r[rows[i]][u0])/(r[rows[i]][6]+PAD);
        if(g>best){pi=i;best=g;}
     }
     int u=rows[pi];rows[pi]=rows[j];rows[j]=u;
     double *p=r[u];
     if(!(AB(p[u0])>1e-12))return 3;
     for(int i=0;i<4;i++)if(i!=u){
        double c=r[i][u0]/p[u0];
        if(!(AB(c)<1e8))return 4;
        eliminate(r[i],p,c);
     }
   }
   for(int i=0;i<4;i++){
     double *r0=r[rows[i]];
     double m0=r0[6]+PAD;
     for(int j=0;j<4;j++)if(j!=i)m0+=AB(r0[cols[j]]);
     double z0=m0/AB(r0[cols[i]]);
     if(!(z0>=0))return 5;
     if(z0>worst[i]){ids[i]=id;worst[i]=z0;}
   }
 }
 int bad=0;
 for(int j=0;j<4;j++){
   printf("chart %d row %d index %d ratio %.8f\n",k,j,ids[j],worst[j]);
   if(!(worst[j]<.9999))bad++;
 }
 return bad;
}
static int uniqueness(void){
 for(int i=0;i<3;i++)if(chart(i))return 1;
 return 0;
}

static inline int boundrow(const double *r){return AB(r[5])>(1+0x1p-42)*(0x1p-65+r[6]+AB(r[0])+AB(r[1])+AB(r[2])+AB(r[3])+AB(r[4]));}

static int collision(const Path *x,const Path *y,Box B,double t,double a,int depth,int it){
 // The transfer tests are dyadic comparisons, including the table centres.
 if(local(B,it,t,a)){nlocal++;return 0;}
 double r[6][7]={0};
 for(int i=0;i<6;i++){
    approw(x,B,i,t,a,1,r[i]);
    approw(y,B,i,t,a,(i==1||i==3||i==4)?1:-1,r[i]);
    if(boundrow(r[i]))return 0;
 }
 int rows[6]={0,1,2,3,4,5};
 for(int n=0;n<5;n++){
   int pi=0,pj=0;
   double best=1e-12;
   for(int i=n;i<6;i++)for(int j=0;j<5;j++){
     double g=AB(r[rows[i]][j])/(r[rows[i]][6]+1e-10);
     if(g>best){pi=i;pj=j;best=g;}
   }
   if(best<.1)break;
   int u=rows[pi];rows[pi]=rows[n];rows[n]=u;
   double *b=r[u];
   for(int i=0;i<6;i++)if(rows[i]!=u){
      double *q=r[rows[i]],c=q[pj]/b[pj];
      if(!(AB(c)<1e8))return 1;
      eliminate(q,b,c);
      if(boundrow(q))return 0;
   }
 }
 if(depth<=0||a<=.000001+.55*norm(B.rad))return 1;
 return collision(x,y,B,t-.5*a,.5*a,depth-1,it)||collision(x,y,B,t+.5*a,.5*a,depth-1,it);
}
static inline int possible(Path *x,Path *y){
 if(!(x->neg||y->neg))return 0;
 for(int i=0;i<4;i++){
  Ball a=x->cover[i],b=y->cover[i];
  if(!(i&1))b=neg(b);
  if(away(plus(a,b))>CUT)return 0;
 }
 return 1;
}
static inline double du(double lambda){
 return min(40.,SQ(113.138/(lambda+1e-10)));
}
static inline int test(Path *x,Path *y,Box B,double s){
 double l=max(0,B.mid[0]-B.rad[0]),p=max(0,B.mid[1]-B.rad[1]);
 if(max(away(x->out[0]),away(y->out[0]))>1+CUT)return 1;
 for(int i=1;i<4;i++)
   if(max(away(x->out[i]),away(y->out[i]))>(i==1?2.7:i==2?8.91:4.65))return 1;
 double D=min(du(l), 12.65/SQ(max(1e-6,1.4142*l)));
 double d=max(5,s);
 if(D+CUT<d)return 2;
 double k=max(0,x->cost[0]+y->cost[0]-CUT);
 double f=max(0,x->cost[1]+y->cost[1]-CUT);
 double v=max(0,x->cost[2]+y->cost[2]-CUT);
 double e=min(12.65,160/d);
 if(k>e||2*f>e||2*(v+d*l*l)>e)return 3;
 double t=max(0,D-s+CUT);
 double cost=away(plus(x->out[0],neg(y->out[0])))-CUT;
 if(!(x->neg||y->neg))cost=lo(plus(x->out[0],y->out[0]))-CUT;
 if(ps(cost)>(e*.5-v-d*l*l)*t)return 4;
 double rem=min(e-k,t), fh=.5*e-f;
 Ball J=plus(x->out[3],y->out[3]);
 if(ps(lo(J)-CUT+l*max(0,d-s))>rem*fh||ps(-hi(J)-CUT-(B.mid[0]+B.rad[0])*t)>rem*fh)return 5;
 if(ps(away(plus(x->out[2],neg(y->out[2])))-CUT)>t*max(0,(e*5.0-d*p*p)))return 6;
 return 0;
}
static long long stage[80],passes[20];
static double support[4]={2,1.5,1,1};
static int examine(Box b,double *w){
 if(b.mid[1]-b.rad[1]>3.163*(b.mid[0]+b.rad[0])+CUT || b.mid[0]-b.rad[0]>.690)return 1;
 if((b.mid[0]-b.rad[0])*(b.mid[2]-b.rad[2])>.5+CUT)return 1;
 Path X,Y;init(&X,b,1);init(&Y,b,-1);
 for(int i=0;i<80;i++){
   hit=i;
   if(!step(&X,b)||!step(&Y,b))return 0;
   for(int j=0;j<4;j++)w[j]=max(w[j],.4*(X.spread[j]+Y.spread[j]));
   double l=(i+1)*DS*2;
   if(l>=5&&possible(&X,&Y)&&collision(&X,&Y,b,.5,.5,17,i))return 0;
   int t=test(&X,&Y,b,l);
   if(t){passes[t]++;return 1;}
 }
 return 1;
}
static void branch(Box b,int depth){
 if(failures>=5)return;
 if(calls>=10000000){failures++;return;}
 if(depth>deepest)deepest=depth;
 calls++; double w[4];for(int i=0;i<4;i++)w[i]=support[i]*b.rad[i];
 hit=0;
 if(examine(b,w)){leaves++;stage[hit]++;return;}
 if(depth>=66){
    failures++;if(failures<3)printf("failure %g %g %g %g r %g %g %g %g at %d\n",b.mid[0],b.mid[1],b.mid[2],b.mid[3],b.rad[0],b.rad[1],b.rad[2],b.rad[3],hit);
    return;}
 int j=0;for(int i=1;i<4;i++)if(w[i]>w[j])j=i;
 if(b.rad[j]<=0x1p-21){failures++;return;}
 b.rad[j]*=.5;b.mid[j]-=b.rad[j];branch(b,depth+1);b.mid[j]+=2*b.rad[j];branch(b,depth+1);
}
int main(int argc,char **argv){
 if(argc==1)return uniqueness();
 int base=0,size=18;
 if(argc>=2)base=atoi(argv[1]);
 if(argc>=3)size=atoi(argv[2]);
 if(argc>3)return 1;
 const int cells=6*9*36*20;
 if(base<0||base>=cells||size<=0||size>cells-base)return 1;
 for(int id=base;id<base+size&&id<cells;id++){
  int i=id,l=i%20,j=(i/20)%36,k=(i/720)%9,a=i/6480;
  Box b={(vec){a*.125+.0625,k*.25+.125,j*.5-8.75,l*.5-4.75},(vec){.0625,.125,.25,.25}};
  branch(b,0);
 }
 printf("%d cells %d nodes %lld leaves %lld steps %lld local %lld depth %d failures %lld\n",
       base,size,calls,leaves,steps,nlocal,deepest,failures);
 return failures||2*leaves!=calls+size?1:0;
}
