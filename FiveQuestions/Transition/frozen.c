/* Frozen passage. Variables k,v,f=-p,g=q and integral of q. */
#include <stdint.h>
#ifdef LEANCC
extern int printf(const char *,...);
extern double sin(double),cos(double),sqrt(double),atof(const char*);
extern int atoi(const char*);
extern int fflush(void*);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#endif
#ifdef __FAST_MATH__
#error Disable unsafe floating-point optimizations
#endif
#define AB __builtin_fabs
#define SQ __builtin_sqrt
static inline double max(double a,double b){return a>b?a:b;}
static inline double min(double a,double b){return a<b?a:b;}
static inline double sq(double x){return x*x;}
static inline double ps(double x){return sq(max(0,x));}
#define DS 0.0625
#define M 13
#define SZ 2060
#define PAD 0x1p-34
#define WIDE 0x1p-29
#define CUT 0x1p-20
typedef double vec __attribute__((vector_size(32)));
static inline vec vi(int i){vec v={0,0,0,0};v[i]=1;return v;}
static inline vec pos(vec a){return (vec){AB(a[0]),AB(a[1]),AB(a[2]),AB(a[3])};}
static inline double sum(vec x){return (x[0]+x[1])+(x[2]+x[3]);}
static inline double norm(vec x){return sum(pos(x));}
typedef struct {double mid,r;} Ball;
static inline Ball plus(Ball a,Ball b){return (Ball){a.mid+b.mid,a.r+b.r+PAD};}
static inline Ball neg(Ball a){return (Ball){-a.mid,a.r};}
static inline Ball scale(Ball a,double m){return (Ball){a.mid*m,a.r*AB(m)+PAD};}
static inline Ball mul(Ball a,Ball b){return (Ball){a.mid*b.mid,a.r*(AB(b.mid)+b.r)+b.r*AB(a.mid)+PAD};}
static inline Ball sqb(Ball a){return mul(a,a);}
static inline double lo(Ball a){return a.mid-a.r;}
static inline double hi(Ball a){return a.mid+a.r;}
static inline double away(Ball a){return max(0,AB(a.mid)-a.r);}
typedef struct {double x,r,d;vec l;} Coeff;
typedef struct {
 vec x,r,Z[SZ]; int n;
 double S,Sr;
} Path;
static int steps;
static inline Coeff u0(double c,double r,int idx){return (Coeff){c,r,0,vi(idx)};}
static inline Coeff add(Coeff a,Coeff b){return (Coeff){a.x+b.x,a.r+b.r,a.d+b.d,a.l+b.l};}
static inline Coeff scalar(Coeff a,double f){return (Coeff){a.x*f,a.r*AB(f),a.d*AB(f),a.l*f};}
static inline Coeff product(Coeff a,Coeff b){
 double r=AB(a.x)*b.r+AB(b.x)*a.r;
 double e=AB(a.x)*b.d+AB(b.x)*a.d;
 double tail=a.r*b.r;
 return (Coeff){a.x*b.x,r+tail,e+tail,a.x*b.l+b.x*a.l};
}
static inline double mag(Coeff a){return AB(a.x)+a.r;}
static inline Coeff join(Coeff *a,int n){Coeff s=a[0];for(int i=1;i<=n;i++)s=add(s,a[i]);return s;}
static inline double dot(vec a,vec b){return sum(a*b);}
static inline vec combine(vec a, vec b,vec c,vec d,vec v){return (a*v[0]+b*v[1])+(c*v[2]+d*v[3]);}
static inline void start(Path *z,double K,double Q,double dk,double dq){
 double p=SQ(1-Q*Q);
 z->x=(vec){K,-.5*K*K*Q/p,-p,Q};
 z->Z[0]=(vec){dk,-K*Q*dk/p,0,0};
 z->Z[1]=(vec){0,-.5*K*K*dq/(p*p*p),Q*dq/p,dq};
 z->Z[2]=(vec){0,sq(dk)+sq(dq)+PAD,0,0};
 z->Z[3]=(vec){0,0,sq(dq)+PAD,0};
 z->r=pos(z->Z[0])+pos(z->Z[1])+pos(z->Z[2])+pos(z->Z[3])+PAD;
 z->n=4;z->S=z->Sr=0;
}
static int step(Path *p){
 const double h=DS;
 steps++;
 if(p->r[0]>.45||p->r[1]>1||p->r[2]>.5||p->r[3]>.5)return 0;
 if(AB(p->x[0])>8||AB(p->x[1])>29||AB(p->x[2])>1.3||AB(p->x[3])>1.3)return 0;
 Coeff k[M+1],v[M+1],f[M+1],g[M+1],u[M+1];
 k[0]=u0(p->x[0],p->r[0],0);v[0]=u0(p->x[1],p->r[1],1);
 f[0]=u0(p->x[2],p->r[2],2);g[0]=u0(p->x[3],p->r[3],3);
 for(int n=0;n<M;n++){
    double t=h/(n+1);k[n+1]=scalar(v[n],t);
    Coeff z={0};
    for(int j=0;2*j<n;j++)z=add(z,product(k[j],k[n-j]));
    if(!(n&1))z=add(z,scalar(product(k[n/2],k[n/2]),.5));
    u[n]=z;
    Coeff q={0},y={0},w={0};
    for(int j=0;j<=n;j++){
        q=add(q,product(k[j],u[n-j]));
        y=add(y,product(k[j],g[n-j]));
        w=add(w,product(k[j],f[n-j]));
    }
    v[n+1]=scalar(add(f[n],scalar(q,-1)),t);
    f[n+1]=scalar(y,t);g[n+1]=scalar(w,-t);
    k[n+1].r+=PAD;k[n+1].d+=PAD;
    v[n+1].r+=PAD;v[n+1].d+=PAD;
    f[n+1].r+=PAD;f[n+1].d+=PAD;
    g[n+1].r+=PAD;g[n+1].d+=PAD;
 }
 Coeff K=join(k,M),V=join(v,M),F=join(f,M),G=join(g,M),Q={0};
 for(int j=0;j<M;j++)Q=add(Q,scalar(g[j],h/(j+1)));
 double tail[M+1]; tail[M]=mag(k[M]);
 for(int j=M-1;j>=0;j--)tail[j]=tail[j+1]+mag(k[j]);
 double kk=0,kf=0,kg=0,ku=0;
 for(int j=0;j<=M;j++){
   kk+=mag(k[j])*tail[M-j]; kf+=mag(f[j])*tail[M-j];
   kg+=mag(g[j])*tail[M-j];
   if(j<M)ku+=(mag(u[j])+PAD)*tail[M-j];
 }
 ku+=.5*kk*tail[0];
 double driver=max(max(max(8*mag(v[M]),mag(f[M])+ku),max(kg,kf)),mag(g[M]));
 double err=(driver+PAD)*(2*h/(M+1))+PAD;
 if(!(err<.25)||p->n+4>SZ)return 0;
 K.d+=err/8+WIDE;V.d+=err+WIDE; F.d+=err+WIDE;G.d+=err+WIDE;
 Q.d+=err+WIDE;
 vec Ra=(vec){K.d,V.d,F.d,G.d};
 vec A0={K.l[0],V.l[0],F.l[0],G.l[0]};
 vec A1={K.l[1],V.l[1],F.l[1],G.l[1]};
 vec A2={K.l[2],V.l[2],F.l[2],G.l[2]};
 vec A3={K.l[3],V.l[3],F.l[3],G.l[3]};
 vec R=Ra;
 double sr=p->Sr+Q.d;
 for(int j=0;j<p->n;j++){
   vec z=p->Z[j],w=combine(A0,A1,A2,A3,z);
   p->Z[j]=w;R+=pos(w);
   sr+=AB(dot(Q.l,z));
 }
 p->S+=Q.x;p->Sr=sr;
 for(int j=0;j<4;j++){p->Z[p->n++]=vi(j)*Ra;}
 R+=WIDE;
 p->r=R;p->x=(vec){K.x,V.x,F.x,G.x};
 return 1;
}

static inline Ball root(Ball a){
 double x=SQ(a.mid);
 return (Ball){x, a.r/(x+SQ(lo(a)))+WIDE};
}
static inline Ball inv(Ball a){
 return (Ball){1/a.mid,a.r/(a.mid*lo(a))+WIDE};
}
static int run(double K,double Q,double dk,double dq,Ball *out,Ball *disp){
 Path X;start(&X,K,Q,dk,dq);
 for(int i=0;i<512;i++)if(!step(&X))return 0;
 Ball k={X.x[0],X.r[0]},v={X.x[1],X.r[1]},p={-X.x[2],X.r[2]},q={X.x[3],X.r[3]};
 if(X.Sr>1 || AB(X.S)>40 || AB(k.mid)+k.r>8 || AB(v.mid)+v.r>30
   || AB(p.mid)+p.r>2 || AB(q.mid)+q.r>2)return 0;
 Ball h=neg(plus(mul(scale(sqb(k),.5),q),mul(v,p)));
 if(lo(h)<20.01)return 0;
 Ball B=plus(mul(scale(sqb(k),.5),p),neg(mul(v,q)));
 Ball r=plus(scale(sqb(sqb(k)),.25),sqb(v));
 if(lo(r)<399||hi(r)>600)return 0;
 Ball A=root(r),ia=inv(A),ir=inv(root(A));
 Ball eta=neg(mul(h,ia)),zeta=mul(B,ia),U=mul(k,ir),V=mul(v,ia);
 Ball u=scale(sqb(U),.5);
 Ball Psi=mul(U,plus(scale(mul(u,plus(sqb(eta),scale(sqb(zeta),-.5))),1./3),
          scale(mul(V,mul(eta,zeta)),-.5)));
 Ball J=plus(mul(B,ir),neg(mul(Psi,ia)));
 if(AB(J.mid)+J.r>1.39)return 0;
 Ball d={X.S,X.Sr},C={1.37084,0.00001};
 Ball R=neg(mul(mul(U,V),plus((Ball){.365,0},scale(C,1./6))));
 Ball T=plus(U,scale(mul(C,mul(U,sqb(U))),1./12));
 Ball L=plus(mul(eta,R),neg(mul(zeta,T)));
 Ball D=plus(plus(d,scale(mul(C,A),.5)),neg(mul(ir,L)));
 J.r+=.005; D.r+=.065;
 *out=J;*disp=D;
 return 1;
}
static int leaves,fail,deepest;
static double impact,rangeLo,rangeHi;
static void edge(int face,double k,double q,double dk,double dq,int depth){
 if(depth>deepest)deepest=depth;
 Ball a,b,c,d;
 if(run(k,q,dk,dq,&a,&c)&&run(k,-q,dk,dq,&b,&d)){
    Ball z=face<2?plus(a,b):plus(c,neg(d));
    if(lo(a)>.01 && ((face==0&&hi(z)<-.02)||(face==1&&lo(z)>.16)
       ||(face==2&&hi(z)<.55)||(face==3&&lo(z)>.79))){
       leaves++;impact=min(impact,lo(a));
       rangeLo=min(rangeLo,lo(z));rangeHi=max(rangeHi,hi(z));
       return;
    }
 }
 if(depth==20){
    if(fail<3)printf("unresolved face %d k %.8f q %.8f\n",face,k,q);
    fail++;return;
 }
 dk*=.5;dq*=.5;
 edge(face,k-dk,q-dq,dk,dq,depth+1);
 edge(face,k+dk,q+dq,dk,dq,depth+1);
}
int main(int argc,char**argv){
 int all=0;
 for(int face=0;face<4;face++){
   if(argc>1&&face!=atoi(argv[1]))continue;
   leaves=fail=deepest=steps=0;impact=rangeLo=1e4;rangeHi=-1e4;
   if(face<2)edge(face,face==0?1./32:5./16,.25,0,.125,0);
   else edge(face,11./64,face==2?.125:.375,9./64,0,0);
   printf("face %d leaves %d failed %d depth %d steps %d I+ >= %.8f range [%.8f,%.8f]\n",face,leaves,fail,deepest,steps,impact,rangeLo,rangeHi);
   if(fail||!leaves)all=1;
   fflush(0);
 }
 return all;
}
