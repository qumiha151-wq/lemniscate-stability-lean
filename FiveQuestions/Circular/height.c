/* One-excursion shooting from the positive equilibrium. See Exhaustion.zh.md. */
#include <stdint.h>
#include <float.h>
#ifdef LEANCC
extern int printf(const char *,...);
#else
#include <stdio.h>
#endif
#if LDBL_MANT_DIG < 64 || DBL_MANT_DIG != 53 || FLT_RADIX != 2 || defined(__FAST_MATH__)
#error Use IEEE binary64, extended precision and strict floating point
#endif
#include "launch.h"
#define M 20
#define WS 1100
#define FA __builtin_fabs
#define LA __builtin_fabsl
#define H 0.125L
#define UP (1.+0x1p-44)
#define EX 0x1p-59
#define ED 0x1p-46
#define TZ 1e-240
typedef double vec __attribute__((vector_size(32)));
typedef struct{ long double x; double b,e; vec q; } jet;
typedef struct{ double c,r; } ball;
typedef struct{
    long double y[4];
    vec w[WS],r;
    int n;
    jet yT[5][M+1];
    double tail;
} track;
static inline double mx(double x,double y){return x>y?x:y;}
static inline vec unit(int i,double x){vec z={0};z[i]=x;return z;}
static inline vec ab(vec z){return (vec){FA(z[0]),FA(z[1]),FA(z[2]),FA(z[3])};}
static inline double dot(vec a,vec b){vec c=a*b;return (c[0]+c[1])+(c[2]+c[3]);}
static inline jet add(jet a,jet b){
   double delta=EX*((double)LA(a.x)+(double)LA(b.x))+ED*(a.b+b.b)+TZ;
   return (jet){a.x+b.x, UP*(a.b+b.b+delta), UP*(a.e+b.e+delta),a.q+b.q};
}
static inline jet sc(jet a,long double t){
   double y=LA(t),d=y*(EX*(double)LA(a.x)+ED*a.b)+TZ;
   return (jet){a.x*t,UP*(a.b*y+d),UP*(a.e*y+d),a.q*(double)t};
}
static inline jet mul(jet a,jet b){
   double l=(double)a.x,r=(double)b.x,x=FA(l),y=FA(r);
   double lin=x*b.b+y*a.b,nonlin=a.b*b.b;
   double d=EX*(x*y)+ED*lin+nonlin+TZ;
   return (jet){a.x*b.x, UP*(lin+d), UP*(x*b.e+y*a.e+d),a.q*r+b.q*l};
}
static inline double mag(jet x){return ((double)LA(x.x)+x.b)*UP+TZ;}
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
static inline ball box(long double x,double r){
    return (ball){(double)x,UP*(r+ED*LA(x)+1e-15)};
}
static inline int bounded(long double x,double m){return LA(x)<m;}
static long long steps,nodes,leaves,reason[8];
static int deepest,maxsteps;
static track path;
static void launch_disk(track *p,int group,double c,double radius){
    /* The independent variable ranges over a complex unit disk. */
    vec r={0},s={0}; double t=c-((2*group+1)/16.);
    for(int j=0;j<4;j++){
        jet z={0},x={t,radius,0,{radius,0,0,0}};
        for(int l=30;l>=0;l--) z=add((jet){launch[group][l][j],0,0,{0}},mul(x,z));
        p->y[j]=z.x;
        s[j]=z.q[0];
        double e=UP*(z.e+3e-18);
        p->w[j+1]=unit(j,e);
        r[j]=UP*(FA(s[j])+e);
    }
    p->n=5; p->w[0]=s; p->r=r;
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
static int expand(track *p){
    jet *k=p->yT[0],*v=p->yT[1],*f=p->yT[2],*g=p->yT[3],*u=p->yT[4];
    steps++;
    if(p->n+4>WS)return 0;
    for(int i=0;i<4;i++){
        if(!(p->r[i]<.6&&bounded(p->y[i],16.)))return 0;
        p->yT[i][0]=(jet){p->y[i],p->r[i],0,unit(i,1.)};
    }
    for(int n=0;n<M;n++){
        jet z={0},a={0},b={0},c={0};
        for(int j=0;2*j<n;j++)z=add(z,mul(k[j],k[n-j]));
        if(!(n&1)) z=add(z,sc(mul(k[n/2],k[n/2]),.5L));
        u[n]=z; /* k^2/2 */
        for(int j=0;j<=n;j++){
            a=add(a,mul(k[j],u[n-j]));
            b=add(b,mul(k[j],g[n-j]));
            c=add(c,mul(k[j],f[n-j]));
        }
        if(n==0)c=add(c,(jet){-.5L});
        long double t=H/(n+1);
        k[n+1]=sc(v[n],t);
        v[n+1]=sc(add(f[n],sc(a,-1)),t);
        f[n+1]=sc(b,t);
        g[n+1]=sc(c,-t);
    }
    u[M]=(jet){0};
    double A=total(k);
    if(!(A<5.&&total(v)<19.&&total(f)<17.&&total(g)<17.))return 0;
    double driver=mx(mx(mag(v[M]),mag(f[M])+cross(k,u)+.5*A*cross(k,k)),
                     mx(cross(k,g),cross(k,f)));
    p->tail=UP*2.*(double)H/(M+1)*driver+TZ;
    return p->tail<.01;
}
static inline vec transport(vec a,vec b,vec c,vec d,vec x){
   return (a*x[0]+b*x[1])+(c*x[2]+d*x[3]);
}
static void advance(track *p){
   jet ends[4];vec r={0};
   for(int j=0;j<4;j++){
       jet a=p->yT[j][0];
       for(int i=1;i<=M;i++)a=add(a,p->yT[j][i]);
       ends[j]=a;
       p->y[j]=a.x;
       r[j]=UP*(a.e+p->tail+ED*a.b+TZ);
   }
   vec b0=ends[0].q,b1=ends[1].q,b2=ends[2].q,b3=ends[3].q;
   vec a={b0[0],b1[0],b2[0],b3[0]},b={b0[1],b1[1],b2[1],b3[1]},
       c={b0[2],b1[2],b2[2],b3[2]},d={b0[3],b1[3],b2[3],b3[3]};
   vec R=r;
   for(int i=0;i<p->n;i++){
       vec z=transport(a,b,c,d,p->w[i]);p->w[i]=z;R+=ab(z);
   }
   for(int j=0;j<4;j++)p->w[p->n++]=unit(j,r[j]);
   p->r=R*(1.+0x1p-40)+TZ;
}
/* The entire disk has radius twice that of the real cell. */
typedef struct {ball y[4][M+1],d[4][M+1];double tail;int ready;} enclosure;
static inline ball eval(const ball *a,ball u,double extra){
   ball b=a[M];
   for(int i=M-1;i>=0;i--)b=sum(prod(b,u),a[i]);
   b.r=UP*(b.r+extra);return b;
}
static void slopes(const track *p,enclosure *e){
    for(int j=0;j<4;j++)for(int i=0;i<=M;i++){
        jet a=p->yT[j][i]; double d=dot(a.q,p->w[0]);
        double z=a.e+ED*a.b+TZ;
        for(int l=1;l<p->n;l++)z+=FA(dot(a.q,p->w[l]));
        e->d[j][i]=box(d,2*z*(1+0x1p-40)+TZ);
    }
    e->ready=1;
}
static int inner(int group){return 27<=group&&group<47;}
static int check_piece(const track *p,enclosure *e,int group,int count,double l,double r,int depth){
    int central=inner(group)&&68<=count&&count<76;
    ball u={(l+r)*.5,(r-l)*.5};
    ball k=eval(e->y[0],u,e->tail);
    if(central&&!(hi(k)<-.75))goto split;
    if(lo(k)>-.75)return 1;
    ball v=eval(e->y[1],u,e->tail);
    if(hi(v)<0.||lo(v)>0.)return 1;
    ball g=eval(e->y[3],u,e->tail);
    if(!inner(group)){
        if(hi(g)<-.09375)return 1;
        goto split;
    }
    if(!central||!(hi(g)<.09375))goto split;
    ball f=eval(e->y[2],u,e->tail),h=sum(f,scale(prod(k,prod(k,k)),-.5));
    if(!(lo(h)>.5))goto split;
    if(!e->ready)slopes(p,e);
    double err=2*e->tail*UP;
    ball dv=eval(e->d[1],u,err),df=eval(e->d[2],u,err);
    if(!(hi(sum(prod(h,df),neg(prod(dv,prod(k,g)))))<0.))goto split;
    if(group==32||group==43||group==44){
       ball dg=eval(e->d[3],u,err);
       ball a=sum(prod(h,dg),neg(prod(dv,sum(lone(.5),neg(prod(k,f))))));
       if(group==32?lo(a)>0.:hi(a)<0.)return 1;
    }else{
       if(group<32||group>44){if(hi(g)<0.)return 1;}
       else if(lo(g)>0.)return 1;
    }
split:
    if(!depth)return 0;
    double m=(l+r)*.5;
    return check_piece(p,e,group,count,l,m,depth-1)&&check_piece(p,e,group,count,m,r,depth-1);
}
static int shoot(int group,double c,double radius,int verbose){
    track *p=&path;
    launch_disk(p,group,c,radius);
    int safe=1,hit=0,ok=1;
    for(int i=0;i<256;i++){
        if(i>maxsteps)maxsteps=i;
        ball k=box(p->y[0],p->r[0]),v=box(p->y[1],p->r[1]);
        ball f=box(p->y[2],p->r[2]),g=box(p->y[3],p->r[3]);
        ball common=sum(scale(prod(v,f),2.),prod(sum(lone(1.),neg(prod(k,k))),g));
        ball plus=sum(common,neg(v)),minus=sum(common,v);
        if(verbose>0&&(i%2==0||i>100))printf(" %d %.7g %.6g %.6g %.6g %.5g %.5g %.4g %.4g %d %d\n",i,k.c,v.c,f.c,g.c,lo(plus),lo(minus),k.r,g.r,safe,ok);
        if(inner(group)&&((i==68&&!(hi(v)<0))||(i==76&&!(lo(v)>0))))return -2;
        if(hi(k)<-.5)hit=1;
        if(!inner(group)){
            if(hi(k)<-.5&&lo(minus)>1.5)return 1;
            if(safe&&lo(plus)>8.5&&lo(minus)>1.5)return 2;
        }
        if(ok&&hit&&lo(k)>.5&&(!inner(group)||i>=76))return 3+inner(group);
        if(!expand(p))return -1;
        enclosure e;e.tail=p->tail;e.ready=0;
        for(int j=0;j<4;j++)for(int m=0;m<=M;m++){
           jet a=p->yT[j][m];
           e.y[j][m]=box(a.x,a.b);
        }
        if(safe&&!(lo(eval(e.y[0],(ball){.5,.5},e.tail))>-.5))safe=0;
        if(ok&&!check_piece(p,&e,group,i,0.,1.,8)){
           if(verbose>0)printf(" piece %d rejected\n",i);
           if(inner(group))return -3;
           ok=0;
        }
        advance(p);
    }
    return -4;
}
static int cost(int group,double c,double radius,int verbose){
    track *p=&path;
    launch_disk(p,group,c,radius);
    int hit=0;
    double D=0.;
    for(int i=0;i<256;i++){
       if(i>maxsteps)maxsteps=i;
       if(!expand(p))return -1;
       ball a[M+1];
       for(int m=0;m<=M;m++){
           jet b=p->yT[0][m]; a[m]=box(b.x,b.b);
       }
       for(int j=0;j<4;j++){
           ball k=eval(a,(ball){(2*j+1)/8.,.125},p->tail);
           if(verbose&&j==0&&i>=70)printf("%d %.6g %.6g + %.5g %d\n",i,D,k.c,k.r,hit);
           if(!(lo(k)>-.5))hit=1;
           if(hit&&!(hi(k)<.5))return -6;
           double d=mx(0.,FA(k.c-1.)-k.r-1e-13);
           D=(D+((double)H/4.)*d*d)*(1.-0x1p-42);
           if(D>15.)return 5;
       }
       advance(p);
    }
    return -4;
}
static int visit(int group,double c,double radius,int depth,int second){
   nodes++;
   if(depth>deepest)deepest=depth;
   int s=second?cost(group,c,radius,0):shoot(group,c,radius,0);
   if(s>0){leaves++;reason[s]++;return 1;}
   if(depth>=42){
      printf("failure %d %.17g %.5g reason %d\n",group,c,radius,s);
      if(second)cost(group,c,radius,1);else shoot(group,c,radius,1);
      return 0;
   }
   return visit(group,c-radius*.25,radius*.5,depth+1,second)&&
          visit(group,c+radius*.25,radius*.5,depth+1,second);
}
int main(void){
  for(int k=0;k<2;k++){
     steps=nodes=leaves=0;
     deepest=maxsteps=0;
     for(int j=0;j<51;j++)
         if(!visit(j,(2*j+1)/16.,.125,0,k))return 1;
     printf("%s nodes %lld leaves %lld depth %d steps %lld max %d\n",
            k?"cost":"shoot",nodes,leaves,deepest,steps,maxsteps);
     if(!k)printf("cuts %lld %lld, outer %lld, inner %lld\n",reason[1],reason[2],reason[3],reason[4]);
  }
  return 0;
}
