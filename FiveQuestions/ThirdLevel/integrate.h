/* Validated Taylor integration for the third-level exclusion. Side s is oriented for
 * forward length; reflected arclength s has k,F,G negated, v unchanged.
 * Initial section at maximum distance from the similarity centre. */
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
#define DS 0.125
#define M 10
#define SZ 192
#define PAD 0x1p-32
#define WIDE 0x1p-28
#define CUT 0x1p-20
typedef double vec __attribute__((vector_size(32)));
static inline vec vi(int i){vec v={0,0,0,0};v[i]=1;return v;}
static inline vec pos(vec a){return (vec){AB(a[0]),AB(a[1]),AB(a[2]),AB(a[3])};}
static inline double sum(vec x){return (x[0]+x[1])+(x[2]+x[3]);}
static inline double norm(vec x){return sum(pos(x));}
typedef struct {double mid,r;} Ball;
static inline Ball plus(Ball a,Ball b){return (Ball){a.mid+b.mid,a.r+b.r};}
static inline Ball neg(Ball a){return (Ball){-a.mid,a.r};}
static inline Ball scale(Ball a,double m){return (Ball){a.mid*m,a.r*AB(m)};}
static inline Ball mul(Ball a,Ball b){return (Ball){a.mid*b.mid,a.r*(AB(b.mid)+b.r)+b.r*AB(a.mid)};}
static inline Ball sqb(Ball a){return mul(a,a);}
static inline double lo(Ball a){return a.mid-a.r;}
static inline double hi(Ball a){return a.mid+a.r;}
static inline double away(Ball a){return max(0,AB(a.mid)-a.r);}
typedef struct {vec mid,rad;} Box;
typedef struct {double x,r,d;vec l;double b;} Coeff;
typedef struct {
 Coeff series[5][M+1];
 vec prev[4],previousR,olderAT;double olderr,err;
 int n;
 vec x,r; // k,v,F,G
 vec Z[SZ+6];
 double ang,angerr,ben,benerr;
 vec at,bt;
 Ball cover[5]; // k,v,f,g,ang
 Ball k,v,f,g,t;
 double B0,cost;
 double w[4];
} Path;
static long long steps;
static const double spanlim=0.97;
static inline void init(Path *p,Box b,int s){
 const double b0=b.mid[0],rw=b.rad[3],bw=b.rad[0],R=b.mid[3];
 p->x=(vec){s*b.mid[1],b.mid[2],s*R,s*R*b0};
 p->Z[0]=(vec){0,0,0,s*R*bw};
 p->Z[1]=(vec){s*b.rad[1],0,0,0};
 p->Z[2]=(vec){0,b.rad[2],0,0};
 p->Z[3]=(vec){0,0,s*rw,s*b0*rw};
 p->Z[4]=(vec){0,0,0,rw*bw};
 p->r=(vec){b.rad[1],b.rad[2],rw,R*bw+b0*rw+rw*bw};
 p->cost=0;p->n=5;p->at=(vec){0,0,0,0};p->bt=p->at;
 p->ang=p->angerr=p->ben=p->benerr=0;
}

static inline Coeff u0(double c,double r,int idx){return (Coeff){c,r,0,vi(idx),0};}
static inline Coeff add(Coeff a,Coeff b){return (Coeff){a.x+b.x,a.r+b.r,a.d+b.d,a.l+b.l,a.b+b.b};}
static inline Coeff scalar(Coeff a,double f){return (Coeff){a.x*f,a.r*AB(f),a.d*AB(f),a.l*f,a.b*f};}
static inline Coeff product(Coeff a,Coeff b){
 double r=AB(a.x)*b.r+AB(b.x)*a.r;
 double e=AB(a.x)*b.d+AB(b.x)*a.d;
 double tail=a.r*b.r;
 return (Coeff){a.x*b.x,r+tail,e+tail,a.x*b.l+b.x*a.l,a.x*b.b+b.x*a.b};
}
static inline double mag(Coeff a){return AB(a.x)+a.r;}
static inline Coeff join(Coeff *a,int n){Coeff s=a[0];for(int i=1;i<=n;i++)s=add(s,a[i]);return s;}
static inline double dot(vec a,vec b){return sum(a*b);}
static inline vec combine(vec a, vec b,vec c,vec d,vec v){return (a*v[0]+b*v[1])+(c*v[2]+d*v[3]);}
static inline Ball hull(Coeff *a,int n){double x=0,r=a[0].r;for(int i=1;i<=n;i++){r+=a[i].r+.5*AB(a[i].x);x+=a[i].x;}
 return (Ball){a[0].x+.5*x,r};}
#define LIMITFAIL (-1)
static int step(Path *p,Box B,double h){
 steps++;
 if(p->r[0]>spanlim||p->r[1]>3*spanlim||p->r[2]>4*spanlim||p->r[3]>4*spanlim)return 0;
 if(AB(p->x[0])>5 || AB(p->x[1])>10 || AB(p->x[2])>39 || AB(p->x[3])>39)return 0;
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
    if(n==0){y.x-=B.mid[0];y.r+=B.rad[0];y.b-=1;w.x-=1;}
    f[n+1]=scalar(y,t);
    g[n+1]=scalar(w,-t);
    k[n+1].r+=PAD;k[n+1].d+=PAD;
    v[n+1].r+=PAD;v[n+1].d+=PAD;
    f[n+1].r+=PAD;f[n+1].d+=PAD;
    g[n+1].r+=PAD;g[n+1].d+=PAD;
 }
 Coeff K=join(k,M),V=join(v,M),F=join(f,M),G=join(g,M);
 Coeff A={0},E={0};
 for(int j=0;j<M;j++){A=add(A,scalar(k[j],h/(j+1)));E=add(E,scalar(u[j],2*h/(j+1)));}
 // All omitted Taylor tails in the unit polydisc have coefficient
 // l1 norm at most E (at most E/8 for curvature). See proof.
 double tail[M+1]; tail[M]=mag(k[M]);
 for(int j=M-1;j>=0;j--)tail[j]=tail[j+1]+mag(k[j]);
 double kk=0,kf=0,kg=0,ku=0;
 for(int j=0;j<=M;j++){
   kk+=mag(k[j])*tail[M-j]; kf+=mag(f[j])*tail[M-j];
   kg+=mag(g[j])*tail[M-j];
   if(j<M)ku+=(mag(u[j])+PAD)*tail[M-j];
 }
 ku+=.5*kk*tail[0];
 double driver=max(max(max(8*mag(v[M]),mag(f[M])+ku),max(kg,kf)),max(kk,mag(k[M])));
 double err=(driver+PAD)*(2*h/(M+1))+PAD;
 if(!(err<.25))return 0;
 double df=0,rf=err;
 for(int j=0;j<=M;j++){df+=f[j].x/(j+1);rf+=f[j].r/(j+1);}
 p->cost+=h*ps(AB(df)-rf-WIDE);
 K.d+=err/8+WIDE;V.d+=err+WIDE; F.d+=err+WIDE;G.d+=err+WIDE;
 A.d+=err+WIDE;E.d+=err+WIDE;
 p->cover[0]=hull(k,M);p->cover[1]=hull(v,M);p->cover[2]=hull(f,M);p->cover[3]=hull(g,M);
 for(int i=0;i<4;i++)p->cover[i].r+=err+WIDE;
 if(p->n>=5+4*26){ // after half time 2
   for(int j=0;j<4;j++){p->prev[j]=p->Z[j];}
   p->previousR=(vec){0,0,0,0};
   for(int j=4;j<p->n;j++)p->previousR+=pos(p->Z[j]);
   p->olderAT=p->at;p->olderr=p->angerr;p->err=err;
   for(int j=0;j<=M;j++){p->series[0][j]=k[j];p->series[1][j]=v[j];p->series[2][j]=f[j];p->series[3][j]=g[j];p->series[4][j]= j ? scalar(k[j-1],h/j) : (Coeff){p->ang,p->angerr+norm(p->at)+WIDE,0,{0,0,0,0},0};}
 }
 vec Ra=(vec){K.d,V.d,F.d,G.d};
 vec A0={K.l[0],V.l[0],F.l[0],G.l[0]};
 vec A1={K.l[1],V.l[1],F.l[1],G.l[1]};
 vec A2={K.l[2],V.l[2],F.l[2],G.l[2]};
 vec A3={K.l[3],V.l[3],F.l[3],G.l[3]};
 vec B0=(vec){K.b,V.b,F.b,G.b};vec R=Ra;
 double ra=p->angerr+A.d,rb=p->benerr+E.d;
 for(int j=0;j<p->n;j++){
   vec z=p->Z[j],w=combine(A0,A1,A2,A3,z);
   if(j==0)w+=B0*B.rad[0];
   p->Z[j]=w;R+=pos(w);
   if(j<4){p->at[j]+=dot(A.l,z);p->bt[j]+=dot(E.l,z);p->w[j]=norm(w);}
   else {ra+=AB(dot(A.l,z));rb+=AB(dot(E.l,z));}
 }
 p->at[0]+=A.b*B.rad[0];p->bt[0]+=E.b*B.rad[0];
 if(p->n>=5+4*26){double xx=0;for(int j=0;j<M;j++)xx+=mag(k[j])*h/(j+1);
 p->cover[4]=(Ball){p->ang,p->olderr+norm(p->olderAT)+xx+err+WIDE};}
 p->ang+=A.x;p->angerr=ra;p->ben+=E.x;p->benerr=rb;
 for(int j=0;j<4;j++){p->Z[p->n++]=vi(j)*Ra;}
 R+=WIDE;
 p->r=R;p->x=(vec){K.x,V.x,F.x,G.x};
 p->k=(Ball){K.x,R[0]}; p->v=(Ball){V.x,R[1]};
 p->f=(Ball){F.x,R[2]};p->g=(Ball){G.x,R[3]};
 p->t=(Ball){p->ang,p->angerr+norm(p->at)};
 p->B0=p->ben-rb-norm(p->bt)-WIDE;
 return 1;
}
