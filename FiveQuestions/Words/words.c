/* Two kinds of turns in a closed orbit. Variables k,v,f=-p,g=q and integral of q. */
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
#define M 15
#define SZ 2450
#define PAD 0x1p-34
#define WIDE 0x1p-29
#define TEST 0x1p-22
#define TICKS 608
typedef double vec __attribute__((vector_size(32)));
static inline vec vi(int i){vec v={0,0,0,0};v[i]=1;return v;}
static inline vec pos(vec a){return (vec){AB(a[0]),AB(a[1]),AB(a[2]),AB(a[3])};}
static inline double sum(vec x){return (x[0]+x[1])+(x[2]+x[3]);}
static inline double norm(vec x){return sum(pos(x));}
/* Ball denotes mid+l*z+[-r,r], z the common scalar in [-1,1]. */
typedef struct {double mid,r,l;} Ball;
static inline Ball fix(double d){return (Ball){d,PAD,0};}
static inline Ball plus(Ball a,Ball b){return (Ball){a.mid+b.mid,a.r+b.r+PAD,a.l+b.l};}
static inline Ball neg(Ball a){return (Ball){-a.mid,a.r,-a.l};}
static inline Ball scale(Ball a,double m){return (Ball){a.mid*m,a.r*AB(m)+PAD,a.l*m};}
static inline double radius(Ball a){return AB(a.l)+a.r;}
static inline Ball mul(Ball a,Ball b){
 return (Ball){a.mid*b.mid,a.r*AB(b.mid)+b.r*AB(a.mid)+radius(a)*radius(b)+PAD,a.l*b.mid+b.l*a.mid};
}
static inline Ball sqb(Ball a){return mul(a,a);}
static inline double lo(Ball a){return a.mid-radius(a);}
static inline double hi(Ball a){return a.mid+radius(a);}
static inline Ball root(Ball a){
 double x=SQ(a.mid),y=SQ(lo(a));
 return (Ball){x,a.r/(2*y)+sq(radius(a))/(8*y*y*y)+WIDE,a.l/(2*x)};
}
static inline Ball inv(Ball a){
 double y=lo(a);
 return (Ball){1/a.mid,a.r/(y*y)+sq(radius(a))/(y*y*y)+WIDE,-a.l/sq(a.mid)};
}
typedef struct {double x,r,d;vec l;} Coeff;
typedef struct {
 vec x,r,Z[SZ]; int n;
 double S,Sl,Sr;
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
 z->Z[0]=(vec){dk,-K*Q*dk/p-.5*K*K*dq/(p*p*p),Q*dq/p,dq};
 z->Z[1]=(vec){0,2*(sq(dk)+sq(dq))+PAD,0,0};
 z->Z[2]=(vec){0,0,sq(dq)+PAD,0};
 z->r=pos(z->Z[0])+pos(z->Z[1])+pos(z->Z[2])+PAD;
 z->n=3;z->S=z->Sl=z->Sr=0;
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
   if(j==0)p->Sl+=dot(Q.l,z);else sr+=AB(dot(Q.l,z));
 }
 p->S+=Q.x;p->Sr=sr;
 for(int j=0;j<4;j++){p->Z[p->n++]=vi(j)*Ra;}
 R+=WIDE;
 p->r=R;p->x=(vec){K.x,V.x,F.x,G.x};
 return 1;
}

static int run(double K,double Q,double dk,double dq,Ball *out,Ball *disp){
 Path X;start(&X,K,Q,dk,dq);
 for(int i=0;i<TICKS;i++)if(!step(&X))return 0;
 vec z=X.Z[0],r0=X.r-pos(z)+PAD;
 Ball k={X.x[0],r0[0],z[0]},v={X.x[1],r0[1],z[1]},p={-X.x[2],r0[2],-z[2]},q={X.x[3],r0[3],z[3]};
 if(X.Sr+AB(X.Sl)>1 || AB(X.S)>40 || AB(k.mid)+radius(k)>8 || AB(v.mid)+radius(v)>30
   || AB(p.mid)+radius(p)>2 || AB(q.mid)+radius(q)>2)return 0;
 Ball h=neg(plus(mul(scale(sqb(k),.5),q),mul(v,p)));
 if(lo(h)<24.01)return 0;
 Ball B=plus(mul(scale(sqb(k),.5),p),neg(mul(v,q)));
 Ball r=plus(scale(sqb(sqb(k)),.25),sqb(v));
 if(lo(r)<575||hi(r)>750)return 0;
 Ball A=root(r),ia=inv(A),ir=inv(root(A));
 Ball eta=neg(mul(h,ia)),zeta=mul(B,ia),U=mul(k,ir),V=mul(v,ia);
 Ball u=scale(sqb(U),.5);
 Ball Psi=mul(U,plus(scale(mul(u,plus(sqb(eta),scale(sqb(zeta),-.5))),1./3),
          scale(mul(V,mul(eta,zeta)),-.5)));
 Ball J=plus(mul(B,ir),neg(mul(Psi,ia)));
 if(AB(J.mid)+radius(J)>.48||lo(u)<-.02||hi(u)>1.02)return 0;
 Ball d={X.S,X.Sr,X.Sl},C={1.37084,.000010001,0};
 const int co[17]={1166198339,450370457,190585046,84191325,38138693,17565403,8185726,3848342,1821604,866968,414467,198880,95733,46207,22355,10837,5264};
 Ball t=plus(fix(1),neg(u)),a=fix(0);
 for(int j=16;j>=0;j--)a=plus(fix(co[j]*0x1p-32),mul(a,t));
 Ball R=neg(mul(mul(U,V),plus(a,scale(C,1./6))));
 Ball T=plus(U,scale(mul(C,mul(U,sqb(U))),1./12));
 Ball L=plus(mul(eta,R),neg(mul(zeta,T)));
 Ball D=plus(plus(d,scale(mul(C,A),.5)),neg(mul(ir,L)));
 J.r+=.00016; D.r+=.0023;
 *out=J;*disp=D;
 return 1;
}
static int leaves,fail,deepest;
static double umin,umax,firstmin,vmin,gmin;
static const int knots[2][14]={
 {19043,19156,19288,19439,19608,19796,20002,20226,20467,20726,21003,21297,0,0},
 {33993,33611,33242,32889,32552,32231,31929,31645,31380,31135,30909,30704,30519,30355}};
/* face: left, right, shorter right, lower, upper. */
static void edge(int kind,int face,int shortpart,double K,double Q,double dk,double dq,int dep){
 if(dep>deepest)deepest=dep;
 Ball a,b,c,d;
 double l=-1,h=1,gg=-1,vv=-1;
 if(run(K,Q,dk,dq,&a,&c)&&run(K,-Q,dk,-dq,&b,&d)){
    Ball U=plus(fix(.288),kind?neg(a):b);
    Ball V=plus(fix(-.288),kind?neg(b):a);
    Ball G=plus(plus(c,neg(d)),neg(fix(kind?1.275:.85)));
    Ball sum=plus(a,b);
    Ball left=plus(G,scale(sum,-.83350));
    Ball right=plus(G,scale(sum,-.75660));
    gg=face==3?-max(hi(left),hi(right)):face==4?min(lo(left),lo(right)):1.;
    vv=face==0?-hi(V):face==1?lo(V):face==2?lo(V):1.;
    l=lo(U);h=hi(U);
    if(l>(shortpart?-.0158:-.026)+TEST && h<(kind?.011:.022)-TEST &&
       gg>.00035+TEST && vv>(face==2?.0435:.055)+TEST){
       leaves++;
       umin=min(umin,l);umax=max(umax,h);
       if(shortpart)firstmin=min(firstmin,l);
       vmin=min(vmin,vv);gmin=min(gmin,gg);
       return;
    }
 }
 if(dep==12){
    if(fail<2)printf("failed %.9f %.9f U [%.7g,%.7g] V %.7g G %.7g\n",K,Q,l,h,vv,gg);
    fail++;return;
 }
 dk*=.5;dq*=.5;
 edge(kind,face,shortpart,K-dk,Q-dq,dk,dq,dep+1);
 edge(kind,face,shortpart,K+dk,Q+dq,dk,dq,dep+1);
}
int main(int argc,char**argv){
 int all=0;
 for(int kind=0;kind<2;kind++)for(int face=0;face<5;face++){
   if(!kind&&face==2)continue;
   if(argc>1&&kind*5+face!=atoi(argv[1]))continue;
   leaves=fail=deepest=steps=0;umin=firstmin=vmin=gmin=1.;umax=-1.;
   int n=kind?13:11,k0=kind?-19:1;
   double width=384./65536;
   if(face<3){
     int j=face==0?kind:face==1?n:11;
     double t=0;
     edge(kind,face,kind&&j<=11,(k0+j)/64.,knots[kind][j]/65536.+t,0,width+t,0);
   }else for(int j=kind;j<n;j++){
     int a=knots[kind][j],b=knots[kind][j+1];
     double t=0,s=0;
     edge(kind,face,kind&&j<11,(k0+j+.5)/64.,(a+b)/131072.+(face==3?-width:width)+(s+t)/2,1./128.,(b-a)/131072.+(s-t)/2,0);
   }
   printf("type %d face %d leaves %d failures %d depth %d steps %d U [%.8f,%.8f] U0 >= %.8f V >= %.8f G >= %.8f\n",kind,face,leaves,fail,deepest,steps,umin,umax,firstmin,vmin,gmin);
   if(fail||!leaves)all=1;
   fflush(0);
 }
 return all;
}
