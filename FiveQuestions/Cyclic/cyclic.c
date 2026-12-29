/* Cyclic joins. Two-parameter Taylor models with propagated local errors. */
#include <stdint.h>
#ifdef LEANCC
extern int printf(const char*,...);
extern double sqrt(double);
extern int atoi(const char*);
extern int fflush(void*);
#else
#include <stdio.h>
#include <math.h>
#include <stdlib.h>
#endif
#include "jets.h"
#ifdef __FAST_MATH__
#error This verifier requires a strict evaluation order
#endif
#define ABS __builtin_fabs
#define ROOT __builtin_sqrt
#define M 15
#define TICKS 320
#define SZ (4*TICKS+4)
#define D 3
#define LEN ((D+2)*(D+1)/2)
#define FLOOR 0x1p-90
#define PROT 0x1p-42
#define GUARD 0x1p-36
#define SMALL 0x1p-48
/* Rounding pads are relative to one-norms, with a small additive floor. */
static inline double mx(double a,double b){return a>b?a:b;}
static inline double mn(double a,double b){return a<b?a:b;}
typedef double V4 __attribute__((vector_size(32)));
static inline V4 unit(int i){V4 v={0};v[i]=1;return v;}
static inline double sum(V4 v){return (v[0]+v[1])+(v[2]+v[3]);}
static inline V4 av(V4 v){return (V4){ABS(v[0]),ABS(v[1]),ABS(v[2]),ABS(v[3])};}
static inline double nv(V4 v){return sum(av(v));}
typedef struct {double a[LEN]; double r,d; V4 lin;} B;
static inline B cn(double x){B t={0};t.a[0]=x;return t;}
static inline double dev(B x){double s=0; for(int i=1;i<LEN;i++)s+=ABS(x.a[i]);return s;}
static inline double val(B x){return ABS(x.a[0])+dev(x)+x.r;}
static inline double rad(B x){return (dev(x)+x.r)*(1+PROT)+FLOOR;}
static inline double upper(B x){return x.a[0]+rad(x);}
static inline double lower(B x){return x.a[0]-rad(x);}
static inline double mag(B x){return val(x)+nv(x.lin);}
static inline B widen(B x,double e){x.r+=e; x.d+=e;return x;}
static inline B sc(B x,double k){
 double e=SMALL*ABS(k)*mag(x)+FLOOR;
 for(int i=0;i<LEN;i++)x.a[i]*=k;
 x.lin*=k; x.d=x.d*ABS(k)+e;x.r=x.r*ABS(k)+e; return x;
}
static inline B plus(B x,B y){
 double e=SMALL*(mag(x)+mag(y))+FLOOR;
 for(int i=0;i<LEN;i++)x.a[i]+=y.a[i];
 x.lin+=y.lin;x.d+=y.d;x.r+=y.r;return widen(x,e);
}
static inline B neg(B a){for(int i=0;i<LEN;i++)a.a[i]=-a.a[i];a.lin=-a.lin;return a;}
static inline B sub(B x,B y){return plus(x,neg(y));}
static inline B mul(B x,B y){
 B t={0};
 double u=ABS(x.a[0]),v=ABS(y.a[0]),p=dev(x),q=dev(y);
 double loss=p*y.r+q*x.r+x.r*y.r+PROT*mag(x)*mag(y)+FLOOR;
 t.a[0]=x.a[0]*y.a[0];
 t.a[1]=x.a[0]*y.a[1]+x.a[1]*y.a[0];
 t.a[2]=x.a[0]*y.a[2]+x.a[2]*y.a[0];
 t.a[3]=x.a[0]*y.a[3]+x.a[1]*y.a[1]+x.a[3]*y.a[0];
 t.a[4]=x.a[0]*y.a[4]+x.a[1]*y.a[2]+x.a[2]*y.a[1]+x.a[4]*y.a[0];
 t.a[5]=x.a[0]*y.a[5]+x.a[2]*y.a[2]+x.a[5]*y.a[0];
 t.a[6]=x.a[0]*y.a[6]+x.a[1]*y.a[3]+x.a[3]*y.a[1]+x.a[6]*y.a[0];
 t.a[7]=x.a[0]*y.a[7]+x.a[1]*y.a[4]+x.a[2]*y.a[3]+x.a[3]*y.a[2]+x.a[4]*y.a[1]+x.a[7]*y.a[0];
 t.a[8]=x.a[0]*y.a[8]+x.a[1]*y.a[5]+x.a[2]*y.a[4]+x.a[4]*y.a[2]+x.a[5]*y.a[1]+x.a[8]*y.a[0];
 t.a[9]=x.a[0]*y.a[9]+x.a[2]*y.a[5]+x.a[5]*y.a[2]+x.a[9]*y.a[0];
 loss+=(ABS(x.a[1])+ABS(x.a[2]))*(ABS(y.a[6])+ABS(y.a[7])+ABS(y.a[8])+ABS(y.a[9]));
 loss+=(ABS(x.a[3])+ABS(x.a[4])+ABS(x.a[5]))*(ABS(y.a[3])+ABS(y.a[4])+ABS(y.a[5])+ABS(y.a[6])+ABS(y.a[7])+ABS(y.a[8])+ABS(y.a[9]));
 loss+=(ABS(x.a[6])+ABS(x.a[7])+ABS(x.a[8])+ABS(x.a[9]))*(ABS(y.a[1])+ABS(y.a[2])+ABS(y.a[3])+ABS(y.a[4])+ABS(y.a[5])+ABS(y.a[6])+ABS(y.a[7])+ABS(y.a[8])+ABS(y.a[9]));

 t.d=loss+u*y.d+v*x.d;
 t.r=loss+u*y.r+v*x.r;
 t.lin=x.lin*y.a[0]+x.a[0]*y.lin;
 return t;
}
static inline B sq(B x){return mul(x,x);}
/* A polynomial guess. No assertion is made until the residual is checked. */
static inline B poly(B x){x.lin=(V4){0};x.r=x.d=0;return x;}
static int bad;
static inline B univar(B x,int root){
 if(!(lower(x)>.1)){bad=1;return cn(0);}
 B h=poly(x);h.a[0]=0;
 B b=cn(root?ROOT(x.a[0]):1/x.a[0]);
 B y=b;
 for(int j=1;j<=D;j++){b=poly(sc(mul(b,h),(root?(1.5/j-1):-1)/x.a[0]));y=poly(plus(y,b));}
 if(!(lower(y)>0)){bad=1;return cn(0);}
 B z=root?sub(sq(y),x):sub(mul(x,y),cn(1));
 return widen(y,(1+PROT)*val(z)/(root?lower(y):lower(x))+GUARD);
}
static inline B iv(B x){return univar(x,0);}
static inline B sr(B x){return univar(x,1);}
typedef struct {B y[4],s[2];V4 col[SZ],r;int n;} Path;
static int steps=0;
static inline void init(Path *p,B K,B Q){
 B w=sr(sub(cn(1),sq(Q)));
 B v=sc(mul(mul(sq(K),Q),iv(w)),-.5);
 B base[]={K,v,w,Q};p->n=4;
 for(int i=0;i<4;i++){
    p->y[i]=poly(base[i]);p->col[i]=unit(i)*base[i].r;
    p->r[i]=base[i].r;
 }
 for(int i=0;i<2;i++)p->s[i]=cn(0);
}
static inline B join(B *x,int m){B b=x[0];for(int j=1;j<=m;j++)b=plus(b,x[j]);return b;}
static inline B integ(B *x){B b=cn(0);for(int j=0;j<M;j++)b=plus(b,sc(x[j],.0625/(j+1)));return b;}
static inline B entry(Path *p,int i){
 B b=p->y[i];b.lin=unit(i);b.r=p->r[i];return b;
}
static int step(Path *p0){
 steps++;
 B k[M+1],v[M+1],p[M+1],q[M+1],u[M+1];
 k[0]=entry(p0,0);v[0]=entry(p0,1);p[0]=entry(p0,2);q[0]=entry(p0,3);
 if(!(nv(p0->r)<.1))return 0;
 for(int i=0;i<M;i++){
    double g=.0625/(i+1);
    B a=cn(0),b=cn(0),e=cn(0),f=cn(0);
    for(int j=0;2*j<i;j++)a=plus(a,mul(k[j],k[i-j]));
    if(!(i&1))a=plus(a,sc(sq(k[i/2]),.5));
    u[i]=a;
    for(int j=0;j<=i;j++){
       b=plus(b,mul(k[j],u[i-j]));
       e=plus(e,mul(k[j],q[i-j]));
       f=plus(f,mul(k[j],p[i-j]));
    }
    k[i+1]=sc(v[i],g);v[i+1]=sc(plus(p[i],b),-g);
    p[i+1]=sc(e,-g); q[i+1]=sc(f,g);
 }
 double rk[M+1],sv=0,sp=0,sq0=0;
 for(int i=M;i>=0;i--){
    rk[i]=val(k[i])+(i==M?0:rk[i+1]);
    sv+=val(v[i]);sp+=val(p[i]);sq0+=val(q[i]);
 }
 if(!(rk[0]<9.99 && sv<30 && sp<4.99 && sq0<4.99))return 0;
 double tk=0,tu=0,tp=0,tq=0;
 for(int i=0;i<=M;i++){
    tk+=val(k[i])*rk[M-i];tp+=val(p[i])*rk[M-i];tq+=val(q[i])*rk[M-i];
    if(i<M)tu+=val(u[i])*rk[M-i];
 }
 tu+=tk*rk[0]*.5;
 double dr=mx(mx(mx(8*val(v[M]),val(p[M])+tu),mx(tp,tq)),mx(val(p[M]),val(q[M])));
 double er=dr*(.125/(M+1))*(1+GUARD)+FLOOR;
 if(!(er<.1))return 0;
 B out[4]={join(k,M),join(v,M),join(p,M),join(q,M)};
 B w[2]={integ(q),integ(p)};
 V4 A[4],d={0};
 for(int i=0;i<4;i++){
    if(!(mag(out[i])<100))return 0;
    d[i]=(out[i].d+(i==0?er/8:er))*(1+PROT)+FLOOR;
    p0->y[i]=poly(out[i]);
    A[i]=(V4){out[0].lin[i],out[1].lin[i],out[2].lin[i],out[3].lin[i]};
 }
 for(int i=0;i<2;i++){
    if(!(mag(w[i])<100))return 0;
    B b=plus(p0->s[i],poly(w[i]));
    double re=w[i].r+er;
    p0->s[i]=widen(b,re+PROT*(re+b.r)+FLOOR);
 }
 V4 r={0};
 for(int j=0;j<p0->n;j++){
    V4 z=p0->col[j];
    V4 y=(A[0]*z[0]+A[1]*z[1])+(A[2]*z[2]+A[3]*z[3]);
    r+=av(y); p0->col[j]=y;
 }
 d+=((av(A[0])*p0->r[0]+av(A[1])*p0->r[1])+(av(A[2])*p0->r[2]+av(A[3])*p0->r[3]))*PROT+FLOOR;
 for(int i=0;i<4;i++)p0->col[p0->n++]=unit(i)*d;
 p0->r=(r+d)*(1+GUARD)+FLOOR;
 return 1;
}

static B osc(int index,B t,B z,B V){
 B v[2];
 for(int k=0;k<2;k++){
    B b=cn(0);
    for(int j=18;j>=0;j--){
       const double *r=coeff[index][k][j];
       int hi=30;while(hi>=0 && r[hi]==0)hi--;
       B a=cn(0);
       if(hi>=0){
          a=cn(r[hi]*0x1p-42);
          for(int i=hi-1;i>=0;i--)a=plus(mul(a,t),cn(r[i]*0x1p-42));
       }
       b=plus(mul(b,z),a);
    }
    v[k]=b;
 }
 return plus(v[0],mul(V,v[1]));
}
static B coefc(void){return widen(cn(1.37083974313339),.000000026);}
static int detail=0;
static int fly(B K,B Q,B *res){
 Path b;bad=0;
 init(&b,K,Q);
 for(int j=0;j<TICKS;j++){
    if(!step(&b)){
       if(detail)printf("bad step %d %.4g\n",j,nv(b.r));
       return 0;
    }
 }
 B state[4];
 for(int i=0;i<4;i++)state[i]=widen(b.y[i],b.r[i]);
 B k=state[0],v=state[1],p=state[2],q=state[3];
 B u0=sc(sq(k),.5),a=sr(plus(sq(u0),sq(v)));
 B H=plus(mul(u0,q),mul(v,p));
 if(detail)printf("k=%.4g r=%.3g a=%.5g H=%.6g ",k.a[0],nv(b.r),a.a[0],upper(H));
 if(!(upper(H)<-12.301 && lower(a)>12 && upper(a)<16))return 0;
 B ia=iv(a),ir=iv(sr(a)),U=mul(k,ir),V=mul(v,ia);
 B t=sub(cn(1),mul(u0,ia));
 B Z=sub(mul(u0,p),mul(v,q)),z=mul(Z,ia);
 if(!(val(t)<1.05 && val(z)<.2499)) return 0;
 B start[]={mul(Z,ir),plus(b.s[0],sc(mul(coefc(),a),.5)),
   plus(b.s[1],mul(coefc(),mul(H,z)))};
 B h=mul(ia,ir);
 const double err[]={.0000101,.0000301,.0000501};
 for(int i=0;i<3;i++){
    B g=cn(0);
    for(int j=3;j>=0;j--){
       B c=osc(4*i+j,t,z,V);
       g=plus(mul(h,g),j%2?c:mul(U,c));
    }
    B r=sub(start[i],mul(i?ir:ia,g));
    if(detail)printf(" %.8g+%.3g+%.3g",r.a[0],dev(r),r.r);
    if(!i && !(val(r)<.75999))return 0;
    res[i]=widen(r,err[i]);
    if(!(val(res[i])<40)) return 0;
 }
 if(detail)printf("\n");
 return !bad;
}
static B dec(double x){return widen(cn(x),SMALL*(ABS(x)+1));}
static B linear(const double *c,B *v){
 B y=dec(c[0]);for(int i=0;i<3;i++)y=plus(y,mul(dec(c[i+1]),v[i]));return y;
}
static const double width[2][3]={{.003,.008,.0024},{.003,.007,.002}};
static const double kval[2][4]={{.55778,-3.93445,.73638,-.20431},{-.88731,3.84822,-.87295,-.05402}};
static const double qval[2][4]={{.35806,-2.85287,.40076,.23057},{-.087235,-2.42635,.38266,.37883}};
static int certify(int j,int h,int s,double u,double v,double du,double dv,double *marks){
 B w[3];
 int l=(h+1)%3,r=(h+2)%3;
 w[h]=cn(s);w[l]=cn(u);w[l].a[1]=du;w[r]=cn(v);w[r].a[2]=dv;
 for(int i=0;i<3;i++)w[i]=mul(w[i],dec(width[j][i]));
 B K=linear(kval[j],w),Q=linear(qval[j],w);
 B x=sub(w[0],dec(.1771));
 B a[3],b[3];
 if(!fly(K,Q,a)||!fly(K,neg(Q),b))return 0;
 B ang=sub(plus(a[2],b[2]),dec(j?-1.51755:1.51755));
 B G=sub(plus(sub(a[1],b[1]),sc(mul(mul(coefc(),x),plus(a[0],b[0])),2)),dec(j?-.6:.6));
 B plusI=plus(sub(a[0],dec(j?.38183:.73185)),mul(w[0],dec(j?4.28:5.92)));
 B minusI=plus(sub(b[0],dec(j?.37765:.02763)),mul(w[0],dec(j?3.92:2.28)));
 double scores[4]={
    (j?.00705:.00629)-val(minusI),
    h==0?lower(sc(ang,s))-.001:1,
    h==1?lower(sc(plusI,s))-(j?.00653:.00728):1,
    h==2?lower(sc(G,s))-.0005:1};
 if(detail)printf("Jm %.6g +-%.4g+%.4g Jp %.6g +-%.4g+%.4g G %.6g +-%.4g+%.4g S %.6g +-%.4g+%.4g\n",minusI.a[0],dev(minusI),minusI.r,plusI.a[0],dev(plusI),plusI.r,G.a[0],dev(G),G.r,ang.a[0],dev(ang),ang.r);
 for(int i=0;i<4;i++)if(!(scores[i]>0x1p-25))return 0;
 for(int i=0;i<4;i++)marks[i]=mn(marks[i],scores[i]);
 return 1;
}

static int nodes,leaves,deepest,fail;
static double bounds[4];
static void cover(int j,int h,int s,double u,double v,double du,double dv,int d){
 nodes++;
 if(d>deepest)deepest=d;
 if(certify(j,h,s,u,v,du,dv,bounds)){leaves++;return;}
 if(fail)return;
 if(d==22){
    fail++;
    printf("unresolved %d %d %d %.9g %.9g %.9g %.9g\n",j,h,s,u,v,du,dv);
    detail=1;certify(j,h,s,u,v,du,dv,bounds);
    return;
 }
 // Split the more influential coordinate.
 double w[]={3,2,1};
 if(w[(h+1)%3]*du >= w[(h+2)%3]*dv){
    cover(j,h,s,u-du/2,v,du/2,dv,d+1);
    cover(j,h,s,u+du/2,v,du/2,dv,d+1);
 }else{
    cover(j,h,s,u,v-dv/2,du,dv/2,d+1);
    cover(j,h,s,u,v+dv/2,du,dv/2,d+1);
 }
}
int main(int argc,char **argv){
 const int lo=argc>1?atoi(argv[1]):0, hi=argc>1?lo+1:12;
 if(lo<0||hi>12)return 2;
 for(int task=lo;task<hi;task++){
    int j=task/6, h=task/2%3, s=task%2?1:-1;
    nodes=leaves=deepest=steps=0;
    for(int i=0;i<4;i++)bounds[i]=1;
    cover(j,h,s,0,0,1,1,0);
    printf("%d %d %d %d %d %d %d %d %.10g %.10g\n",
      task,j,h,s,nodes,leaves,deepest,steps,bounds[0],bounds[1+h]);
    fflush(0);
    if(fail)return 1;
 }
 return 0;
}
