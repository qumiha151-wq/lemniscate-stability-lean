#include "integrate.h"
#define A4 157.914

static inline void approw(const Path *p,Box B,int j,double t,double a,double r[7]){
 Coeff z=p->series[j][0];double tm=1,rr=0,dr=0;
 for(int h=1;h<=M;h++){
  Coeff b=p->series[j][h];
  dr+=h*b.x*tm;
  rr+=h*a*(b.r+.5*(h-1)*a*AB(b.x));
  tm*=t;
  z=add(z,scalar(b,tm));
 }
 for(int i=0;i<4;i++)r[i]+=dot(z.l,p->prev[i])+(j==4?p->olderAT[i]:0)+(i==0?z.b*B.rad[0]:0);
 r[4]+=dr*a;r[5]+=z.x;
 r[6]+=z.d+dot(pos(z.l),p->previousR)+(j==4?p->olderr:0)+rr+p->err+4*WIDE;
}

static const vec origin={0,1900885./1048576,0,1735263./1048576};
static const double tc=748085./1048576;
#define RL 0x1p-12
static const vec local_rad={RL,RL,2*RL,RL};
static const double time_rad=8*RL;

static long long nlocal;
static inline int local(Box B, int i,double t,double a){
 if(i!=34 || AB(t-tc)+a>.5*time_rad)return 0;
 for(int j=0;j<4;j++)if(AB(B.mid[j]-origin[j])+B.rad[j]>.5*local_rad[j])return 0;
 return 1;
}
// All errors remain in an l1 coefficient ball, even after row operations.
static void eliminate(double *q,const double *b,double c){
 double m=q[6]+AB(c)*b[6];
 for(int j=0;j<6;j++){
    m+=0x1p-42*(AB(q[j])+AB(c)*AB(b[j]));
    q[j]-=c*b[j];
 }
 q[6]=(m+0x1p-65)*(1+0x1p-42);
}
static int uniqueness(void){
 Box B={origin,local_rad};
 Path X,Y;init(&X,B,1);init(&Y,B,-1);
 for(int n=0;n<=34;n++){
    if(!step(&X,B,DS)||!step(&Y,B,DS))return 0;
 }
 double r[5][7]={0};
 for(int i=0;i<5;i++){
   approw(&Y,B,i,tc,time_rad,r[i]);
   if(i==1||i==4)for(int j=0;j<=5;j++)r[i][j]=-r[i][j];
   approw(&X,B,i,tc,time_rad,r[i]);
 }
 int rows[5]={0,1,2,3,4};
 for(int n=0;n<5;n++){
   int pi=n;
   for(int i=n+1;i<5;i++)
     if(AB(r[rows[i]][n])/(r[rows[i]][6]+PAD)>AB(r[rows[pi]][n])/(r[rows[pi]][6]+PAD))pi=i;
   int u=rows[pi];rows[pi]=rows[n];rows[n]=u;
   double *b=r[u];
   if(AB(b[n])<1e-15)return 0;
   for(int i=0;i<5;i++)if(i!=u){
       double c=r[i][n]/b[n];if(!(AB(c)<1e8))return 0;
       eliminate(r[i],b,c);
   }
 }
 int success=1;
 for(int i=0;i<5;i++){
   double *a=r[rows[i]],m=a[6]+PAD;
   for(int j=0;j<5;j++)if(i!=j)m+=AB(a[j]);
   printf("row %d %12.7g %12.7g error ratio %.7g\n",i,a[i],m,m/AB(a[i]));
   if(!(m<.9999*AB(a[i])))success=0;
 }
 return success;
}

static inline int boundrow(const double *r){return AB(r[5])>(1+0x1p-42)*(0x1p-65+r[6]+AB(r[0])+AB(r[1])+AB(r[2])+AB(r[3])+AB(r[4]));}
static long long atstart[20];
static int collision(const Path *x,const Path *y,Box B,double t,double a,int depth,int it){
 if(local(B,it,t,a)){nlocal++;return 0;}
 double r[5][7]={0};atstart[depth]++;
 for(int i=0;i<5;i++){
    approw(y,B,i,t,a,r[i]);
    if(i==1||i==4)for(int j=0;j<=5;j++)r[i][j]=-r[i][j];
    approw(x,B,i,t,a,r[i]);
    if(boundrow(r[i]))return 0;
 }
 int rows[5]={0,1,2,3,4};
 for(int n=0;n<5;n++){
   int pi=0,pj=0;
   double best=1e-12;
   for(int i=n;i<5;i++)for(int j=0;j<5;j++){
     double g=AB(r[rows[i]][j])/(r[rows[i]][6]+1e-10);
     if(g>best){pi=i;pj=j;best=g;}
   }
   if(best<.1)break;
   int u=rows[pi];rows[pi]=rows[n];rows[n]=u;
   double *b=r[u];
   for(int i=0;i<5;i++)if(rows[i]!=u){
      double *q=r[rows[i]],c=q[pj]/b[pj];
      if(!(AB(c)<1e8))return 1;
      eliminate(q,b,c);
      if(boundrow(q))return 0;
   }
 }
 if(depth<=0)return 1;
 if(depth<=7 && a<=1e-6+1.5*(B.rad[0]+B.rad[1]+B.rad[2]+B.rad[3]))return 1;
 return collision(x,y,B,t-.5*a,.5*a,depth-1,it)||collision(x,y,B,t+.5*a,.5*a,depth-1,it);
}
static inline int possible(Path *x,Path *y){
 for(int i=0;i<5;i++){Ball a=x->cover[i],b=y->cover[i];if(i==1||i==4)b=neg(b);if(away(plus(a,b))>1e-9)return 0;}
 return 1;
}
static inline int test(Path *x,Path *y,Box B,double s){
 double b=B.mid[0]+B.rad[0],R=B.mid[3]+B.rad[3];
 if(max(away(x->k),away(y->k))>3.72||max(away(x->v),away(y->v))>6.90)return 1;
 if(max(max(away(x->f),away(y->f)),max(away(x->g),away(y->g)))>31)return 1;
 if( sq(away(x->f))+sq(away(x->g))>(1+b*b)*sq(R)+1e-7 || sq(away(y->f))+sq(away(y->g))>(1+b*b)*sq(R)+1e-7)return 1;
 double k=max(x->B0+y->B0-CUT,0),f=max(x->cost+y->cost-CUT,0);
 double delta=max(0,away(plus(x->t,neg(y->t)))-CUT);
 if(delta>6.284 || sq(SQ(k*s)+delta)>A4)return 2;
 double g=lo(plus(x->g,y->g))-CUT;
 double l=max(6.62,s);
 if(l>10.568)return 3;
 double kb=A4/l-k,fb=A4/(2*l)-f;
 if(kb<0||fb<0||kb*fb<ps(l-s+g))return 4;
 double m=max(0,min(10.568-s,SQ(kb*fb)-g));
 if(m+CUT<l-s||kb*m+CUT<delta*delta)return 5;
 return 0;
}
static int hit;
static long long pass[160],depthhits[160],stage[160],calls=0,leaves=0,failures=0;
static double support[4]={.8,1.,.62,1.};
static int examine(Box b,double *w){
 if((b.mid[1]+b.rad[1])*(b.mid[3]+b.rad[3])<1-1e-8)return 1;
 if((b.mid[1]-b.rad[1])>0&&.25*sq(sq(b.mid[1]-b.rad[1]))+sq(max(0,AB(b.mid[2])-b.rad[2]))>47.0)return 1;
 Path X,Y;init(&X,b,1);init(&Y,b,-1);
 for(int i=0;i<43;i++){
   hit=i;
   if(!step(&X,b,DS)||!step(&Y,b,DS))return 0;
   for(int j=0;j<4;j++)w[j]=max(w[j],.27*(X.w[j]+Y.w[j]));
   double l=(i+1)*DS*2;
   if(l>=6.62&&possible(&X,&Y)&&collision(&X,&Y,b,.5,.5,16,i))return 0;
   int t=test(&X,&Y,b,l);
   if(t){pass[t]++;return 1;}
 }
 return 1;
}
static int deepest;
static void branch(Box b,int depth){
 if(depth>deepest)deepest=depth;
 calls++; double w[4];for(int i=0;i<4;i++)w[i]=support[i]*b.rad[i];
 hit=0;
 if(examine(b,w)){leaves++;depthhits[depth]++;stage[hit]++;return;}
 if(depth>=72){
    failures++;if(failures<3)printf("failure %g %g %g %g r %g %g %g %g at %d\n",b.mid[0],b.mid[1],b.mid[2],b.mid[3],b.rad[0],b.rad[1],b.rad[2],b.rad[3],hit);
    return;}
 int j=0;for(int i=1;i<4;i++)if(w[i]>w[j])j=i;
 if(b.rad[j]<=0x1p-21){failures++;return;}
 b.rad[j]*=.5;b.mid[j]-=b.rad[j];branch(b,depth+1);b.mid[j]+=2*b.rad[j];branch(b,depth+1);
}
// Each of 1008 jobs covers a prescribed rational cell.  No arguments
// means check just the local uniqueness lemma.  -1 runs every cell.
int main(int argc,char **argv){
 if(argc==1)return uniqueness()?0:1;
 int id=atoi(argv[1]);
 if(id< -1||id>=1008)return 2;
 if(id==-1 && !uniqueness())return 1;
 steps=0;
 int ncells=0;
 for(int i=0;i<1008;i++)if(id==-1||i==id){
   int l=i%9,k=(i/9)%7,j=(i/63)%4,a=i/252;
   Box b={(vec){a+.5,j+.5,2*k-6,l+.5},(vec){.5,.5,1,.5}};
   branch(b,0);ncells++;
 }
 printf("%d cells %d nodes %lld leaves %lld steps %lld local %lld depth %d failures %lld\n",
       id,ncells,calls,leaves,steps,nlocal,deepest,failures);
 return failures||2*leaves!=calls+ncells?1:0;
}
