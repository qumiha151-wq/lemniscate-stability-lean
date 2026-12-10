/* Directed fixed-point verification of centered pure-elastic shooting.
   Q44 data, integer arithmetic throughout. */
#include <stdint.h>
extern int printf(const char *,...);
extern int atoi(const char *);
extern void exit(int);
#define PRId64 "lld"
#define assert(x) do {if(!(x)){printf("assertion failed at %d\n",__LINE__);exit(4);}} while(0)

typedef int64_t Z;
typedef __int128 W;
enum {N=8, M=3*N+1, HS=128};
static const Z F=(Z)1<<44;
typedef struct { Z x[M]; } Poly;
typedef struct { Z x[4][2]; } Node;
typedef struct { Z lo,hi; } Box;
static Z mn(Z a,Z b){return a<b?a:b;}
static Z mx(Z a,Z b){return a>b?a:b;}
static Z ab(Z a){return a<0?-a:a;}
static Z cast(W x){if(x>INT64_MAX/4||x<INT64_MIN/4){printf("overflow\n");exit(5);}return (Z)x;}
static Z ceilp(W x,Z d){assert(x>=0&&d>0);return cast((x+d-1)/d);}
static Z mulup(Z a,Z b){assert(a>=0&&b>=0);return ceilp((W)a*b,F);}
static int rows=0, leaves=0, bad=0;
static int local=0;

/* Each polynomial product coefficient has error <1 Q44 unit, since
   truncation follows summation of the integer products, not vice versa. */
static Poly prod(Poly a,int na,Poly b,int nb){
  Poly c={0};
  for(int n=0;n<=na+nb;n++){
    W t=0;
    for(int j=mx(0,n-nb);j<=mn(n,na);j++) t+=(W)a.x[j]*b.x[n-j];
    c.x[n]=cast(t/F);
  }
  return c;
}
static Z coefficient(const Poly *a,int na,const Poly *b,int nb,int n) {
  W t=0;for(int j=mx(0,n-nb);j<=mn(n,na);j++) t+=(W)a->x[j]*b->x[n-j];
  return cast(t/F);
}
static Z mass(Poly a,int m){Z v=0;for(int n=0;n<=m;n++) v+=ab(a.x[n]);return v;}
static Box tube(Poly p, Poly q,Z err) {
  Z r=mass(q,N)+err;
  Box t={p.x[0]-r,p.x[0]+r};
  for(int n=1;n<=N;n++){t.lo+=mn(0,p.x[n]);t.hi+=mx(0,p.x[n]);}
  return t;
}
static Z size(Box x){return mx(ab(x.lo),ab(x.hi));}
static int excludes(Box x){return x.lo>0||x.hi<0;}

/* x(u,sigma)=P(u)+sigma D(u), 0<=u<=1, |sigma|<=1, physical time h*u.
   Residual in the u time variable is evaluated independently below. */
static int step(Node *x,Z *rad,Box box[4],Z *variation,Box *pSensitivity) {
  const Z boot=F/16;
  Poly P[4]={0},D[4]={0},kk={0};
  for(int i=0;i<4;i++){P[i].x[0]=x->x[i][0];D[i].x[0]=x->x[i][1];}
  for(int n=0;n<N;n++){
    for(int i=0;i<4;i++)if(mass(P[i],n)>(i==1?24:16)*F||mass(D[i],n)>4*F)return 0;
    kk.x[n]=coefficient(P,n,P,n,n);
    Z c3=coefficient(&kk,n,P,n,n), c2d=coefficient(&kk,n,D,n,n);
    Z pp=coefficient(P,n,P+3,n,n),pm=coefficient(P,n,P+2,n,n);
    Z dp=coefficient(D,n,P+3,n,n)+coefficient(P,n,D+3,n,n);
    Z dm=coefficient(D,n,P+2,n,n)+coefficient(P,n,D+2,n,n);
    Z div=HS*(n+1);
    P[0].x[n+1]=P[1].x[n]/div; D[0].x[n+1]=D[1].x[n]/div;
    P[1].x[n+1]=(-c3-2*P[2].x[n])/(2*div);
    D[1].x[n+1]=(-3*c2d-2*D[2].x[n])/(2*div);
    P[2].x[n+1]=-pp/div; D[2].x[n+1]=-dp/div;
    P[3].x[n+1]=(pm+(n==0?F:0))/div; D[3].x[n+1]=dm/div;
  }
  /* Coefficient residual below degree N is caused only by fixed-point
     truncation in the recurrence. Higher degrees are evaluated explicitly.
     The guarded l1 sizes also justify all int128 products and the error
     allowance. Even with a first-product error of 1 in every coefficient,
     convolution with a polynomial of l1 size <=16 costs at most 16 units
     per coefficient. The largest cubic term has factor 3/2. The allowance
     of 128 Q44 units per coefficient/mode bounds all polynomial errors. */
  for(int i=0;i<4;i++)if(mass(P[i],N)>(i==1?24:16)*F||mass(D[i],N)>4*F)return 0;
  kk=prod(P[0],N,P[0],N);
  Poly dd=prod(D[0],N,D[0],N);
  Poly k3=prod(kk,2*N,P[0],N), k2d=prod(kk,2*N,D[0],N);
  Poly kd2=prod(dd,2*N,P[0],N), d3=prod(dd,2*N,D[0],N);
  Z waste[4]={0},derWaste[4]={0};
  for(int j=0;j<4;j++)derWaste[j]=waste[j]=16*N*N+ceilp((W)(3*N+1)*4*128,HS);
  for(int n=N;n<=3*N;n++) {
    if(n==N){
      waste[0]+=ceilp(ab(P[1].x[n])+ab(D[1].x[n]),HS);
      waste[1]+=ceilp(ab(P[2].x[n])+ab(D[2].x[n]),HS);
      derWaste[0]+=ceilp(ab(D[1].x[n]),HS);
      derWaste[1]+=ceilp(ab(D[2].x[n]),HS);
    }
    waste[1]+=ceilp(ab(k3.x[n])+3*ab(k2d.x[n]),2*HS);
    derWaste[1]+=ceilp(3*ab(k2d.x[n]),2*HS);
  }
  waste[1]+=ceilp(3*mass(kd2,3*N)+mass(d3,3*N),2*HS);
  for(int i=2;i<=3;i++){
    int j=5-i;
    Poly z0=prod(P[0],N,P[j],N),z1=prod(D[0],N,P[j],N),z2=prod(P[0],N,D[j],N);
    Poly z3=prod(D[0],N,D[j],N);
    for(int n=N;n<=2*N;n++){
      waste[i]+=ceilp(ab(z0.x[n])+ab(z1.x[n])+ab(z2.x[n]),HS);
      derWaste[i]+=ceilp(ab(z1.x[n])+ab(z2.x[n]),HS);
    }
    waste[i]+=ceilp(mass(z3,2*N),HS);
  }
  Z res=waste[0]+ceilp(waste[1]+waste[2]+waste[3],2);
  Box k=tube(P[0],D[0],boot),p=tube(P[2],D[2],2*boot),q=tube(P[3],D[3],2*boot);
  Z biggest=size(k),smallest=excludes(k)?mn(ab(k.lo),ab(k.hi)):0;
  Z high=ceilp((W)3*biggest*biggest,8*F),low=cast((W)3*smallest*smallest/(8*F));
  Z stiff=mx(ab(F-high),ab(F-low));
  Z mu=mx(stiff+ceilp(size(p)+size(q),4),stiff+F/2);
  mu=mx(mu,ceilp(size(q),4)+F/2);
  mu=mx(mu,ceilp(size(p),4));
  if(mu>=HS*F)return 0;
  Z next=ceilp((W)(*rad+res)*HS*F,HS*F-mu);
  if(next>=boot)return 0;
  *rad=next;
  if(local){
    Z dk=mass(D[0],N),dp=mass(D[2],N),dq=mass(D[3],N);
    Z ek=dk+next,ep=dp+2*next,eq=dq+2*next;
    Z residual=derWaste[0]+ceilp(derWaste[1]+derWaste[2]+derWaste[3],2);
    Z vv=ceilp(3*(W)mulup(mulup(ek,2*mass(P[0],N)+ek),dk),2);
    Z vp=mulup(eq,dk)+mulup(ek,dq),vq=mulup(ep,dk)+mulup(ek,dp);
    residual+=ceilp(vv+vp+vq,2*HS);
    *variation=ceilp((W)(*variation+residual)*HS*F,HS*F-mu);
    if(*variation>=F)return 0;
    Poly zero={0};*pSensitivity=tube(D[2],zero,2*(*variation));
  }
  for(int i=0;i<4;i++){
    box[i]=tube(P[i],D[i],(i==0?1:2)*next);
    x->x[i][0]=x->x[i][1]=0;
    for(int n=0;n<=N;n++){x->x[i][0]+=P[i].x[n];x->x[i][1]+=D[i].x[n];}
  }
  return 1;
}

/* Exclude simultaneous k,P,Q roots over the time strip, pruning only
   when the accumulated bending already exceeds the bound. The central
   slope cell also encloses sensitivity throughout the return window. */
static int cell(Z l,Z u){
  Node x={0}; x.x[1][0]=(l+u)/2; x.x[1][1]=(u-l)/2;
  assert(x.x[1][0]-x.x[1][1]==l&&x.x[1][0]+x.x[1][1]==u);
  Z radius=0,variation=0,energy=0;
  for(int n=0;n<576;n++){
    if(10*energy>81*F&&(!local||n>=560))return 1;
    Box a[4],sensitivity={0,0};if(!step(&x,&radius,a,&variation,&sensitivity))return 0;
    Z kfloor=excludes(a[0])?mn(ab(a[0].lo),ab(a[0].hi)):0;
    energy+=cast((W)kfloor*kfloor/(HS*F));
    /* d>7/2 and d*B<=9*pi imply B<396/49<81/10. */
    if(local){
      if(n==551&&x.x[0][0]-ab(x.x[0][1])-radius<=0)return 0;
      if(n==559&&x.x[0][0]+ab(x.x[0][1])+radius>=0)return 0;
      if(n>=552&&n<560&&(a[1].hi>=0||sensitivity.hi>=0))return 0;
      if(n>=447&&(n<552||n>=560)&&!excludes(a[0])&&!excludes(a[2])&&!excludes(a[3]))return 0;
    }else if(n>=447&&!excludes(a[0])&&!excludes(a[2])&&!excludes(a[3]))return 0;
    if(local)continue;
  }
  return 1;
}
static void recur(Z l,Z u,int depth) {
  rows++;
  if(cell(l,u)){leaves++;return;}
  if(depth>=25){
    bad++; if(bad<=20)printf("unresolved [%"PRId64",%"PRId64"]/2^44\n",l,u);
    return;
  }
  Z m=(u+l)/2;recur(l,m,depth+1);recur(m,u,depth+1);
}
int main(int argc,char **argv){
  if(argc!=3&&argc!=4){printf("usage: enclose start_1024 end_1024 [local]\n");return 2;}
  local=(argc==4);
  Z a=atoi(argv[1]),b=atoi(argv[2]);
  if(a<0||b<=a||b>21504)return 2;
  for(Z j=a;j<b;j+=8){
    Z end=mn(j+8,b);
    recur(j*(F/1024),end*(F/1024),0);
  }
  printf("numerator interval [%"PRId64",%"PRId64"]/1024 boxes=%d tested=%d unresolved=%d\n",a,b,leaves,rows,bad);
  return bad?1:0;
}
