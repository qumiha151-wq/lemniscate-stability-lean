/* Taylor enclosures at an extremum of signed curvature. */
#include <stdint.h>
#ifdef LEANCC
extern int printf(const char *,...);
extern int atoi(const char*);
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
#define DS 0.25
#define M 11
#define SZ 336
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

/* The four parameters are lambda, beta, H(0), J(0). */
typedef struct {double x,r,d,a;vec l;double b;} Term;
typedef struct {double x,e;vec a;} Row;
typedef struct {
  Term series[6][M+1];
  vec prev[4],rem;
  Row prevint[2],integ[2]; // H^2 - k^2/2 and v H
  vec x,r,Z[SZ];
  int n,side,neg;
  double cost[3]; // k^2, H^2, v^2
  double err;
  Ball cover[4],out[4];
  double spread[4];
} Path;
static long long steps;
static inline void init(Path *p,Box b,int s){
 p->x=(vec){1,0,b.mid[2],s*b.mid[3]};
 p->Z[0]=p->Z[1]=(vec){0,0,0,0};
 p->Z[2]=vi(2)*b.rad[2];p->Z[3]=vi(3)*(s*b.rad[3]);
 p->r=(vec){0,0,b.rad[2],b.rad[3]};
 for(int i=0;i<3;i++)p->cost[i]=0;
 p->n=4;p->side=s;p->neg=0;
 p->integ[0]=p->integ[1]=(Row){0};
}

static inline Term u0(double c,double r,int i){return (Term){c,r,0,0,vi(i),0};}
static inline Term add(Term x,Term y){
 return (Term){x.x+y.x,x.r+y.r,x.d+y.d,x.a+y.a,x.l+y.l,x.b+y.b};
}
static inline Term scaleT(Term x,double t){
 return (Term){x.x*t,x.r*AB(t),x.d*AB(t),x.a*t,x.l*t,x.b*t};
}
static inline Term mulT(Term a,Term b){
 double r=AB(a.x)*b.r+AB(b.x)*a.r, e=AB(a.x)*b.d+AB(b.x)*a.d;
 double g=a.r*b.r;
 return (Term){a.x*b.x,r+g,e+g,a.x*b.a+b.x*a.a,a.x*b.l+b.x*a.l,a.x*b.b+b.x*a.b};
}
static inline double mag(Term a){return AB(a.x)+a.r;}
static inline Term join(Term *a){Term s=a[0];for(int i=1;i<=M;i++)s=add(s,a[i]);return s;}
static inline double dot(vec a,vec b){return sum(a*b);}
static inline vec combine(vec a,vec b,vec c,vec d,vec v){return (a*v[0]+b*v[1])+(c*v[2]+d*v[3]);}
static inline Ball hull(Term *a,double err){
 double x=0,r=a[0].r;
 for(int i=1;i<=M;i++){r+=a[i].r+.5*AB(a[i].x);x+=a[i].x;}
 return (Ball){a[0].x+.5*x,r+err+WIDE};
}
static inline double total(Term *p){
 double u=0;for(int i=0;i<=M;i++)u+=mag(p[i]);
 return u+PAD;
}
static inline double cross(Term *a, Term *b){
 double acc=0,p=0;
 for(int i=M;i>=0;i--){p+=mag(a[i]);acc+=p*mag(b[M-i]);}
 return acc;
}
static inline double vol(Term *a,double err){
 double d=0,r=err;
 for(int i=0;i<=M;i++){d+=a[i].x/(i+1);r+=a[i].r/(i+1);}
 return DS*ps(AB(d)-r-WIDE);
}
static int step(Path *p,Box B){
 steps++;
 if(p->n+4>SZ)return 0;
 if(p->r[0]>.57||p->r[1]>1.25||p->r[2]>1.91||p->r[3]>1.91)return 0;
 if(AB(p->x[0])>1.6||AB(p->x[1])>4.15||AB(p->x[2])>10.86||AB(p->x[3])>6.85)return 0;
 Term *k=p->series[0], *v=p->series[1], *f=p->series[2], *g=p->series[3],
       *d=p->series[4], *e=p->series[5],u[M+1];
 for(int i=0;i<4;i++)p->series[i][0]=u0(p->x[i],p->r[i],i);
 for(int i=0;i<2;i++){p->prevint[i]=p->integ[i];p->series[i+4][0]=(Term){0};}
 Term a=(Term){B.mid[0],B.rad[0],0,1,{0,0,0,0},0};
 for(int n=0;n<M;n++){
    double t=DS/(n+1);
    Term z={0},ff={0};
    for(int j=0;2*j<n;j++){z=add(z,mulT(k[j],k[n-j]));ff=add(ff,mulT(f[j],f[n-j]));}
    ff=scaleT(ff,2);
    if(!(n&1)){z=add(z,scaleT(mulT(k[n/2],k[n/2]),.5));ff=add(ff,mulT(f[n/2],f[n/2]));}
    u[n]=z;
    Term q={0},y={0},w={0},vf={0};
    for(int j=0;j<=n;j++){
        q=add(q,mulT(k[j],u[n-j]));
        y=add(y,mulT(k[j],g[n-j]));
        w=add(w,mulT(k[j],f[n-j]));
        vf=add(vf,mulT(v[j],f[n-j]));
    }
    if(n==0){y.x-=p->side*B.mid[1];y.r+=B.rad[1];y.b-=p->side;w=add(w,scaleT(a,-1));}
    k[n+1]=scaleT(v[n],t);
    v[n+1]=scaleT(add(mulT(a,f[n]),scaleT(q,-1)),t);
    f[n+1]=scaleT(y,t);
    g[n+1]=scaleT(w,-t);
    d[n+1]=scaleT(add(ff,scaleT(z,-1)),t);
    e[n+1]=scaleT(vf,t);
    for(int l=0;l<6;l++){p->series[l][n+1].r+=PAD;p->series[l][n+1].d+=PAD;}
 }
 u[M]=(Term){0};
 Term K=join(k),V=join(v),F=join(f),G=join(g),D=join(d),E=join(e);
 double A=total(k);
 if(A>4.5||total(v)>10||total(f)>20||total(g)>20)return 0;
 double kk=cross(k,k),k3=cross(k,u)+.5*A*kk;
 double driver=max(max(4*mag(v[M]),mag(f[M])+k3),max(cross(k,g),cross(k,f)));
 driver=max(driver,.25*max(cross(f,f)+.5*kk,cross(v,f)));
 double err=2*DS/(M+1)*(driver+8*PAD)+PAD;
 if(!(err<.25))return 0;
 p->err=err;
 p->cost[0]+=vol(k,err*.25);p->cost[1]+=vol(f,err);p->cost[2]+=vol(v,err);
 for(int i=0;i<4;i++)p->cover[i]=hull(p->series[i],i?err:.25*err);
 if(lo(p->cover[0])<=CUT)p->neg=1;
 for(int j=0;j<4;j++)p->prev[j]=p->Z[j];
 p->rem=(vec){0};
 vec R=(vec){K.d+.25*err+WIDE,V.d+err+WIDE,F.d+err+WIDE,G.d+err+WIDE};
 vec A0={K.l[0],V.l[0],F.l[0],G.l[0]};
 vec A1={K.l[1],V.l[1],F.l[1],G.l[1]};
 vec A2={K.l[2],V.l[2],F.l[2],G.l[2]};
 vec A3={K.l[3],V.l[3],F.l[3],G.l[3]};
 vec L={K.a,V.a,F.a,G.a},B0={K.b,V.b,F.b,G.b},R0=R;
 Row di=p->integ[0], ei=p->integ[1];
 di.x+=D.x;di.e+=D.d+4*err+WIDE;
 ei.x+=E.x;ei.e+=E.d+4*err+WIDE;
 for(int j=0;j<p->n;j++){
    vec z=p->Z[j],w=combine(A0,A1,A2,A3,z);
    if(j==0)w+=L*B.rad[0];
    if(j==1)w+=B0*B.rad[1];
    p->Z[j]=w;R+=pos(w);
    if(j<4){
       di.a[j]+=dot(D.l,z)+(j==0?D.a*B.rad[0]:j==1?D.b*B.rad[1]:0);
       ei.a[j]+=dot(E.l,z)+(j==0?E.a*B.rad[0]:j==1?E.b*B.rad[1]:0);
       p->spread[j]=norm(w);
    }else{
       di.e+=AB(dot(D.l,z));ei.e+=AB(dot(E.l,z));p->rem+=pos(z);
    }
 }
 p->integ[0]=di;p->integ[1]=ei;
 for(int j=0;j<4;j++)p->Z[p->n++]=vi(j)*R0;
 R+=WIDE;
 p->r=R;p->x=(vec){K.x,V.x,F.x,G.x};
 for(int j=0;j<4;j++)p->out[j]=(Ball){p->x[j],R[j]};
 return 1;
}
/* z = t+a*y in the last step. Accumulate one row of a 5-variable
   affine enclosure. The sixth component is the constant. */
static inline void approw(const Path *p,Box B,int j,double t,double a,double s,double r[7]){
 const Term *u=p->series[j];
 Term z=u[0];double tm=1,rr=0,dr=0;
 for(int m=1;m<=M;m++){
  Term q=u[m];
  dr+=m*q.x*tm;
  rr+=m*a*(q.r+.5*(m-1)*a*AB(q.x));
  tm*=t;
  z=add(z,scaleT(q,tm));
 }
 Row old=j>=4?p->prevint[j-4]:(Row){0};
 for(int i=0;i<4;i++)r[i]+=s*(dot(z.l,p->prev[i])+old.a[i]+(i==0?z.a*B.rad[0]:i==1?z.b*B.rad[1]:0));
 r[4]+=s*dr*a;r[5]+=s*(z.x+old.x);
 r[6]+=z.d+dot(pos(z.l),p->rem)+old.e+rr+(j>=4?4:1)*p->err+8*WIDE;
}
