/* Support flow in two parameters. All radii are Euclidean radii per scalar.
   Compile without floating point contraction. See Rotation.zh.md. */
#include <stdint.h>
#include <float.h>
#ifdef LEANCC
typedef void FILE;
extern FILE *fopen(const char*,const char*);
extern __SIZE_TYPE__ fread(void*,__SIZE_TYPE__,__SIZE_TYPE__,FILE*);
extern int fclose(FILE*);
extern int printf(const char*,...);
extern int atoi(const char*);

extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#if LDBL_MANT_DIG < 64 || DBL_MANT_DIG != 53 || FLT_RADIX != 2 || defined(__FAST_MATH__)
#error Requires strict floating point
#endif
#define M 17
#ifdef LONG_FLIGHT
#define WS 3780
#else
#define WS 1290
#endif
#define FA __builtin_fabs
#define SQRT __builtin_sqrt
#define UP (1.+0x1p-43)
#define EX 0x1p-47
#define ED 0x1p-45
#define TZ 1e-160
typedef double vec __attribute__((vector_size(32)));
typedef struct{double x,b,e,a;vec q;} jet;
typedef struct{double c,r;} ball;
typedef struct{
    vec y, w[WS], r;
    int n;
    jet yT[5][M+1],d,B;
    double tail,H;
} track;
static void check(int t){if(!t){printf("failed assertion\n");exit(2);}}
static inline double mx(double x,double y){return x>y?x:y;}
static inline vec unit(int i,double x){vec z={0};z[i]=x;return z;}
static inline vec ab(vec z){return (vec){FA(z[0]),FA(z[1]),FA(z[2]),FA(z[3])};}
static inline double dot(vec a,vec b){vec c=a*b;return (c[0]+c[1])+(c[2]+c[3]);}
static inline jet add(jet a,jet b){
   double delta=EX*(FA(a.x)+FA(b.x))+ED*(a.b+b.b)+TZ;
   return (jet){a.x+b.x,UP*(a.b+b.b+delta),UP*(a.e+b.e+delta),a.a+b.a,a.q+b.q};
}
static inline jet sc(jet a,double t){
   double y=FA(t),d=y*(EX*FA(a.x)+ED*a.b)+TZ;
   return (jet){a.x*t,UP*(a.b*y+d),UP*(a.e*y+d),a.a*t,a.q*t};
}
static inline jet mul(jet a,jet b){
   double x=FA(a.x),y=FA(b.x);
   double lin=x*b.b+y*a.b,nonlin=a.b*b.b;
   double d=EX*(x*y)+ED*lin+nonlin+TZ;
   return (jet){a.x*b.x,UP*(lin+d),UP*(x*b.e+y*a.e+d),a.a*b.x+b.a*a.x,a.q*b.x+b.q*a.x};
}
static inline double mag(jet x){return (FA(x.x)+x.b)*UP+TZ;}
static inline double hi(ball a){return a.c+a.r;}
static inline double lo(ball a){return a.c-a.r;}
static inline ball sum(ball a,ball b){
    return (ball){a.c+b.c,(a.r+b.r+ED*(FA(a.c)+FA(b.c))+TZ)*UP};
}
static inline ball neg(ball a){return (ball){-a.c,a.r};}
static inline ball scale(ball a,double t){
    return (ball){a.c*t,UP*(FA(t)*(a.r+ED*FA(a.c))+TZ)};
}
static inline ball prod(ball a,ball b){
    return (ball){a.c*b.c,UP*(FA(a.c)*b.r+a.r*(FA(b.c)+b.r)+ED*FA(a.c*b.c)+TZ)};
}
static inline ball lone(double v){return (ball){v,0.};}
static inline ball box(double x,double r){return (ball){x,UP*(r+ED*FA(x)+1e-15)};}
static long long steps,nodes,leaves;
static int deepest,maxsteps;
static track path;
typedef struct{double a[24][24][2][4],aa[4],au[4],uu[4];} seed;
static seed launch[352];
static void readfile(void){
    FILE *f=fopen("rays.bin","rb");
    check(f!=0&&sizeof(seed)==36960&&fread(launch,36960,224,f)==224);
    fclose(f);
#ifdef EXTRA
    f=fopen("plus.bin","rb");
    check(f!=0&&fread(launch+224,36960,128,f)==128);
    fclose(f);
#endif
}
static inline vec vector4(const double *a){return (vec){a[0],a[1],a[2],a[3]};}
static void trig(double t,double *c,double *s){
    check(FA(t)<=16.);
    long double r=(long double)t/32,z=-r*r,b=1,a=1;
    for(int j=10;j>=1;j--){
        a=1+z*a/((2*j-1)*(2*j));
        b=1+z*b/((2*j+1)*(2*j));
    }
    b*=r;
    for(int j=0;j<5;j++){long double v=a*a-b*b;b=2*a*b;a=v;}
    *c=(double)a;*s=(double)b;
}
/* Physical initial argument = phi + offset + rise*p.
   Its diameter is controlled independently of any change of coordinates. */
static int start(track *p,int m,double x,double y,double rx,double ry){
    int scale=m>=96&&m<224;
    double stem=scale?(2*(m-96)+1)/256.:(m>=224?(2*(m-224)+65)/128.:(2*m-127)/128.);
    double A=scale?32.:16.,off=scale?0.:-4.1875,rise=scale?0.:5.5;
    double angle=x+off+rise*y,u=A*(y-stem),ut=A*ry;
    double at=rise*ry,da=UP*(rx+FA(at)+TZ);
    if(da>.125||FA(u)+ut>.25)return 0;
    double c,s,C=1,S=0;trig(angle,&c,&s);
    const seed *co=launch+m;
    vec Y={0},T={0},U={0};
    for(int i=0;i<24;i++){
        vec re={0},im={0},dr={0},di={0};
        for(int j=23;j>=0;j--){
            dr=dr*u+re; di=di*u+im;
            re=re*u+vector4(co->a[i][j][0]);
            im=im*u+vector4(co->a[i][j][1]);
        }
        Y+=re*C-im*S;T-=(re*S+im*C)*(double)i;
        U+=dr*C-di*S;
        double t=C*c-S*s;S=S*c+C*s;C=t;
    }
    Y[0]+=1.;
    p->y=Y;p->w[0]=T*rx;p->w[1]=T*at+U*ut;
    vec rad=(vector4(co->aa)*(.5*da*da)+vector4(co->au)*(da*ut)+
             vector4(co->uu)*(.5*ut*ut))*UP+3e-13;
    p->r=(ab(p->w[0])+ab(p->w[1])+rad)*UP;
    for(int j=0;j<4;j++)p->w[j+2]=unit(j,rad[j]);
    p->n=6;
    jet zj={y,ry,0.,ry,{0}};
    p->d=scale?zj:(jet){.x=1.};
    p->B=scale?(jet){.x=-1.}:zj;
    return 1;
}
static double total(const jet *a){
    double s=0; for(int i=0;i<=M;i++)s+=mag(a[i]);
    return UP*s+TZ;
}
/* Sum of terms of total degree at least M in a*b. */
static double cross(const jet *a,const jet *b){
    double y=0,s=0;
    for(int j=0;j<=M;j++){y+=mag(b[M-j]);s+=y*mag(a[j]);}
    return UP*s+TZ;
}
static int expand(track *p,double H,int scale){
    jet *k=p->yT[0],*v=p->yT[1],*f=p->yT[2],*g=p->yT[3],*u=p->yT[4];
    steps++;
    if(p->n+4>WS)return 0;
    for(int i=0;i<4;i++){
        if(!(p->r[i]<.75&&FA(p->y[i])<64.))return 0;
        p->yT[i][0]=(jet){p->y[i],p->r[i],0.,0.,unit(i,1.)};
    }
    for(int n=0;n<M;n++){
        jet z={0},a={0},b={0},c={0};
        for(int j=0;2*j<n;j++)z=add(z,mul(k[j],k[n-j]));
        if(!(n&1))z=add(z,sc(mul(k[n/2],k[n/2]),.5));
        u[n]=z;
        for(int j=0;j<=n;j++){
            a=add(a,mul(k[j],u[n-j]));
            b=add(b,mul(k[j],g[n-j]));
            c=add(c,mul(k[j],f[n-j]));
        }
        jet y=k[n];
        if(!n){a=add(a,(jet){.x=-.5});y=add(y,(jet){.x=-1});}
        if(scale){
            a=mul(p->d,a);
            b=add(mul(p->d,b),sc(y,-1.));
            c=add(c,sc(mul(p->d,y),.5));
        }else{
            b=add(mul(p->B,y),b);
            c=add(c,sc(y,.5));
        }
        double t=H/(n+1);
        k[n+1]=sc(v[n],t);
        v[n+1]=sc(add(f[n],sc(a,-1)),t);
        f[n+1]=sc(b,t);
        g[n+1]=sc(c,-t);
    }
    u[M]=(jet){0};
    double A=total(k),D=mag(p->d),E=mag(p->B);
    double L=mx(1.+1.5*D*(A+.01)*(A+.01),
       mx(E+D*(total(g)+A+.02),total(f)+A+.02+D/2));
    if(!(L*H<8.9&&A<64.&&total(v)<96.&&total(f)<96.&&total(g)<96.))return 0;
    double driver=mx(mx(mag(v[M]),mag(f[M])+D*(cross(k,u)+.5*A*cross(k,k))),
                     mx(D*cross(k,g)+E*mag(k[M]),cross(k,f)+.5*D*mag(k[M])));
    p->H=H;
    p->tail=UP*2.*H/(M+1)*driver+TZ;
    return p->tail<.01;
}
static inline vec transport(vec a,vec b,vec c,vec d,vec x){
   return (a*x[0]+b*x[1])+(c*x[2]+d*x[3]);
}
static void advance(track *p){
   jet ends[4];vec r={0},cor={0};
   for(int j=0;j<4;j++){
       jet a=p->yT[j][0];
       for(int i=1;i<=M;i++)a=add(a,p->yT[j][i]);
       ends[j]=a;
       p->y[j]=a.x;
       cor[j]=a.a;
       r[j]=UP*(a.e+p->tail+ED*a.b+TZ);
   }
   vec b0=ends[0].q,b1=ends[1].q,b2=ends[2].q,b3=ends[3].q;
   vec a={b0[0],b1[0],b2[0],b3[0]},b={b0[1],b1[1],b2[1],b3[1]},
       c={b0[2],b1[2],b2[2],b3[2]},d={b0[3],b1[3],b2[3],b3[3]};
   vec R=r;
   for(int i=0;i<p->n;i++){
       vec z=transport(a,b,c,d,p->w[i]);
       if(i==1)z+=cor;
       p->w[i]=z;R+=ab(z);
   }
   for(int j=0;j<4;j++)p->w[p->n++]=unit(j,r[j]);
   p->r=R*(1.+0x1p-40)+TZ;
}
static inline ball eval(const ball *a,ball u,double extra){
   ball b=a[M];
   for(int i=M-1;i>=0;i--)b=sum(prod(b,u),a[i]);
   b.r=UP*(b.r+extra);return b;
}
static inline void series(ball *a,const track *p,int j){
    for(int i=0;i<=M;i++){
        jet v=p->yT[j][i];a[i]=box(v.x,v.b);
    }
}
static inline ball sq(ball t){return prod(t,t);}
static inline double dist(ball a,double x){return mx(0.,FA(a.c-x)-a.r-1e-12);}
static inline double Low(ball a){return lo(a)-1e-11;}
static inline double High(ball a){return hi(a)+1e-11;}
typedef struct{ball k,v,f,g,D,B,pl,mi;} state;
static state get(const track *p){
    for(int j=0;j<4;j++)check(FA(p->y[j])<128.&&p->r[j]<128.);
    ball k=box(p->y[0],p->r[0]),v=box(p->y[1],p->r[1]);
    ball f=box(p->y[2],p->r[2]),g=box(p->y[3],p->r[3]);
    ball D=box(p->d.x,p->d.b),B=box(p->B.x,p->B.b);
    ball pl=sum(sum(scale(prod(v,f),2),prod(prod(sum(lone(1),neg(sq(k))),g),D)),
        neg(prod(B,sq(sum(k,lone(-1))))));
    ball mi=sum(pl,scale(prod(v,D),2));
    return (state){k,v,f,g,D,B,pl,mi};
}
static double chooseH(const track*p){
   double x=FA(p->y[0])+p->r[0];
   if(x>4||FA(p->y[3])>20.)return .0625;
   if(x>1.85||FA(p->y[2])>4||FA(p->y[3])>8.)return .125;
   return .25;
}


/* Re-express the real enclosure along the first column. The old column
   carrying the rate stays in place. Roundoff correction has its own columns. */
static double norm4(vec z){return mx(mx(FA(z[0]),FA(z[1])),mx(FA(z[2]),FA(z[3])));}
#ifndef KEEP_COLUMNS
static inline double form(vec a,vec b){return dot(a,b);}
#ifdef LONG_FLIGHT
static track backup[345];
#else
static track backup[85];
#endif
static long long edges,grows,stalls;
static int splitmax;
static int reslice(track *p,int sign){
   if(p->n+4>WS)return 0;
   vec v=p->w[0]; double m=norm4(v);
   if(!(m>1e-9&&m<1.))return 0;
   vec z=v/m;
   if(p->y[3]>1.75&&FA(p->y[0])<.72&&
       FA(p->y[1])<1.8)z=(vec){1.,.625,.375,0};
   double w=form(z,v);
   if(!(FA(w)>.25*m))return 0;
   double u=1.;
   for(int j=1;j<p->n;j++)u+=FA(form(z,p->w[j])/w);
   if(!(u<35.))return 0;
   /* Use the same floating point projection coefficients twice. */
   u*=1.+0x1p-39;
   vec t=.5*u*v;
   p->y+=sign*t;
   p->w[0]=t;
   vec r=ab(t);
   for(int j=1;j<p->n;j++){
       vec a=p->w[j];
       vec b=a-(form(z,a)/w)*v;
       r+=ab(b);p->w[j]=b;
   }
   for(int i=0;i<4;i++)p->w[p->n++]=unit(i,1e-12);
   p->r=r*(1.+0x1p-39)+1.1e-12;
   return 1;
}
static void save(track *dest,const track *src){
   dest->n=src->n;dest->y=src->y;dest->r=src->r;
   dest->d=src->d;dest->B=src->B;
   __builtin_memcpy(dest->w,src->w,sizeof(vec)*src->n);
}
#endif
