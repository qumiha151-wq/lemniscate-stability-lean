/* Integer Taylor models for the reflection branch.  Three parameters,
 * in order: lambda, starting H (swapped on charts 1 and 2), half-period.  Truncate after total
 * degree 3. All errors use the sum of absolute coefficients. */
#ifdef LEANCC
extern int printf(const char*,...);
extern int atoi(const char*);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#include "centers.h"
typedef long long I;
typedef __int128 Wide;
#define P 58
#define O (1LL<<P)
#define C 20
#define M 16
#define N (k1==2?48:40)
typedef struct {I x[C]; I e;} Poly;
static int px[C],py[C],pz[C],dg[C],slot[C][C];
static void check(int h){if(!h){printf("check failed\n");exit(1);}}
static I ab(I t){check(t> -31*O && t<31*O);return t<0?-t:t;}
static I add(I x,I y){I v;check(!__builtin_add_overflow(x,y,&v));return v;}
static I max(I x,I y){return x>y?x:y;}
static I min(I x,I y){return x<y?x:y;}
static I absnorm(const Poly *p){
 I t=p->e;
 for(int i=0;i<C;i++)t=add(t,ab(p->x[i]));
 check(t<=30*O);return t;
}
static void init(void){
 int n=0;
 for(int d=0;d<=3;d++)for(int i=d;i>=0;i--)for(int j=d-i;j>=0;j--){
   px[n]=i;py[n]=j;pz[n]=d-i-j;dg[n]=d;n++;
 }
 check(n==C);
 for(int i=0;i<C;i++)for(int j=0;j<C;j++){
    slot[i][j]=-1;
    for(int k=0;k<C;k++)if(px[i]+px[j]==px[k]&&py[i]+py[j]==py[k]&&pz[i]+pz[j]==pz[k])slot[i][j]=k;
 }
}
static Poly plus(Poly a,Poly b){
 for(int i=0;i<C;i++)a.x[i]=add(a.x[i],b.x[i]);
 a.e=add(a.e,b.e);
 return a;
}
static I neg(I v){check(v!=(-9223372036854775807LL-1));return -v;}
static Poly sub(Poly a,Poly b){
 for(int i=0;i<C;i++)a.x[i]=add(a.x[i],neg(b.x[i]));
 a.e=add(a.e,b.e);
 return a;
}
static Poly divi(Poly a,I b){
 I t=add(a.e,b-1)/b;
 for(int i=0;i<C;i++){t=add(t,a.x[i]%b!=0);a.x[i]/=b;}
 a.e=t;return a;
}
static Poly mul(Poly a,Poly b){
 I A[4]={0},B[4]={0};Wide z[C]={0};
 for(int i=0;i<C;i++){
   A[dg[i]]=add(A[dg[i]],ab(a.x[i]));B[dg[i]]=add(B[dg[i]],ab(b.x[i]));
 }
 I an=add(add(A[0],A[1]),add(A[2],A[3])),bn=add(add(B[0],B[1]),add(B[2],B[3]));
 check(add(an,a.e)<=30*O && add(bn,b.e)<=30*O);
 Wide rem=(Wide)an*b.e+(Wide)a.e*(bn+b.e);
 for(int i=0;i<=3;i++)for(int j=4-i;j<=3;j++)rem+=(Wide)A[i]*B[j];
 for(int i=0;i<C;i++)for(int j=0;j<C && dg[i]+dg[j]<=3;j++){
   z[slot[i][j]]+=(Wide)a.x[i]*b.x[j];
 }
 check(rem<(Wide)(30*O)*O);
 Poly c={{0},(I)((rem+O-1)>>P)};
 for(int k=0;k<C;k++){
   check(z[k] > -(Wide)(30*O)*O && z[k]<(Wide)(30*O)*O);
   c.x[k]=(I)(z[k]>>P);
   c.e+=((z[k]&(O-1))!=0);
 }
 return c;
}
static I total(Poly *p){
 I n=0;for(int i=0;i<=M;i++)n=add(n,absnorm(p+i));return n;
}
static I cross(Poly *a,Poly *b){
 check(total(a)<4*O && total(b)<4*O);
 Wide t=0; I p=0;
 for(int i=M;i>=0;i--){
   p=add(p,absnorm(a+i));
   t+=(Wide)p*absnorm(b+M-i);
 }
 check(t<(Wide)(20*O)*O);return (I)((t+O-1)>>P);
}
static I halfprod(I a,I b){return (I)(((Wide)a*b+2*O-1)>>(P+1));}
static void show(Poly p){
 for(int i=0;i<C;i++)printf("%lld ",p.x[i]);
 printf("%lld\n",p.e);
}
#include "wedge.h"
static void cell(int k1,int id){
 Angle ang[40*SUB];
 double l=id/4096.;
 I h=(I)((k1==2?centre2(l,0):k1?centre1(l,0):centre0(l,0))*O),q=(I)((k1==2?centre2(l,1):k1?centre1(l,1):centre0(l,1))*O);
 Poly a=k1?(Poly){{h,0,O/8192},0}:(Poly){{id*(O/4096),O/4096},0};
 Poly tau={{q,0,0,k1?O/512:O/256},0};
 check(absnorm(&tau)<(k1==2?12:9)*O && absnorm(&a)<O/2);
 Poly t=divi(tau,N);
 Poly r[7]={{ {O},0 },{{0},0},{{h,0,O/1024},0}};
 if(k1)r[2]=(Poly){{id*(O/4096),O/4096},0};

 for(int i=0;i<N;i++){
   Poly k[M+1],v[M+1],f[M+1],g[M+1],u[M+1],a1[M+1],a2[M+1],a3[M+1];
   Poly *w[7]={k,v,f,g,a1,a2,a3};
   for(int j=0;j<7;j++)w[j][0]=r[j];
   for(int n=0;n<M;n++){
     Poly s={0},d={0},x={0},y={0},z={0};
     for(int j=0;j<=n;j++){
       s=plus(s,mul(k[j],k[n-j]));d=plus(d,mul(f[j],f[n-j]));
       y=plus(y,mul(k[j],g[n-j]));z=plus(z,mul(k[j],f[n-j]));
     }
     u[n]=divi(s,2);
     for(int j=0;j<=n;j++)x=plus(x,mul(k[j],u[n-j]));
     k[n+1]=divi(mul(t,v[n]),n+1);
     v[n+1]=divi(mul(t,sub(mul(a,f[n]),x)),n+1);
     f[n+1]=divi(mul(t,y),n+1);
     g[n+1]=divi(mul(t,sub(n==0?a:(Poly){0},z)),n+1);
     a1[n+1]=divi(mul(t,sub(d,u[n])),n+1);
     a2[n+1]=divi(mul(t,k[n]),n+1);
     a3[n+1]=divi(mul(t,s),n+1);
   }
   u[M]=(Poly){0};
   I K=total(k);
   check(K<=2*O&&total(v)<=2*O&&total(f)<=2*O&&total(g)<=2*O);
   I kk=cross(k,k),k3=add(cross(k,u),halfprod(K,kk));
   I drv=max(max(absnorm(v+M),add(absnorm(f+M),k3)),max(cross(k,f),cross(k,g)));
   drv=max(drv,max(kk,max(absnorm(k+M),add(cross(f,f),(kk+1)/2))));
   check(drv<O);
   /* 2*max(9/40,12/48)/17 < 1/32 */
   I tail=(drv+31)/32+1;
   if(!k1)angle_box(ang+SUB*i,a2,tail);
   for(int j=0;j<7;j++){
     r[j]=w[j][0];for(int n=1;n<=M;n++)r[j]=plus(r[j],w[j][n]);
     r[j].e=add(r[j].e,tail);
     check(absnorm(r+j)<12*O);
   }
   I high=add(v[0].x[0],absnorm(v)-ab(v[0].x[0]));
   for(int n=1;n<=M;n++)high=add(high,absnorm(v+n)+min(0,v[n].x[0]));
   high=add(high,tail);
   if(k1==2){
     I top=add(k[0].x[0],absnorm(k)-ab(k[0].x[0]));
     I bot=add(k[0].x[0],-(absnorm(k)-ab(k[0].x[0])));
     for(int j=1;j<=M;j++){
       I v0=absnorm(k+j),v1=k[j].x[0];
       top=add(top,v0+min(0,v1));bot=add(bot,-v0+max(0,v1));
     }
     check(add(bot,-tail)>-O);
     if(i>=N/2){check(add(top,tail)<0);continue;}
   }
   if(high>=0){
     I mid=v[1].x[0],rad=absnorm(v+1)-ab(mid);
     for(int n=2;n<=M;n++){I a0=absnorm(v+n);check(a0<=(31*O)/n);rad=add(rad,n*a0);}
     /* Use the equation for v' to bound its Taylor tail. */
     rad=add(rad,drv+9*tail);
     if(!((i<=1&&add(mid,rad)<0)||(i>=N-2&&add(mid,-rad)>0))){
       printf("velocity %d %d %lld %lld %lld\n",id,i,high,mid,rad);exit(1);
     }
   }
 }
 if(!k1)wedge(ang,r+5,id);
 printf("%d %lld %lld\n",id,h,q);
 show(r[1]);show(r[k1?3:4]);show(r[0]);show(r[5]);show(mul(divi(tau,4),r[6]));show(r[2]);
}
int main(int argc,char**argv){
 init();
 int k=argc>1?atoi(argv[1]):0;
 int lo=k==2?1600:k?-768:-112,hi=k==2?3264:k?3840:968;
 int left=argc>2?atoi(argv[2]):lo;
 int right=argc>3?atoi(argv[3]):hi;
 int stride=argc>4?atoi(argv[4]):1;
 if(k<0 || k>2)return 1;
 if(left<lo || right>hi || left>right||stride<=0||stride>1000)return 1;
 for(int i=left;i<=right;i+=stride)cell(k,i);
 return 0;
}
