#define EXTRA
#include "rays.h"
static inline ball shift(ball a,double v){return sum(a,lone(v));}
static inline double boundPsi(ball k,ball v){
   /* a=5/4, d=25/64 */
   ball x=shift(k,-1.);
   return High(scale(sum(sq(sum(v,scale(x,5./32.))),
      scale(prod(sq(x),shift(sq(shift(k,1.)),1.+25./256.)),.25)),1.25));
}
static int passage(int seen,state s){
    int prior=seen||High(s.k)<-.5||Low(s.pl)>33.5+mx(0.,-4*Low(s.B))||
        (High(s.k)<4.5&&2*Low(s.pl)>20.-8*Low(s.B)+boundPsi(s.k,neg(s.v))+1e-9);
    int central=Low(s.k)>.5||Low(s.mi)>17.5+mx(0.,-4*Low(s.B))||
        (Low(s.k)>-4.5&&2*Low(s.mi)>6.25-8*Low(s.B)+boundPsi(neg(s.k),s.v)+1e-9);
    return prior&&central;
}
/* x, y denote launch angle and pitch of the original tile. */
static double xlo,xhi,blo,bhi;
static int pairtest(int m,ball v,ball F,ball G,double lower,double upper){
   if(m<64)return Low(sum(G,scale(prod(v,F),9./32.)))>0.;
   if(m>=78)return Low(F)>0.;
   if(!(Low(F)>-.3125))return 0;
   if(!(Low(v)>1.8125||High(sum(G,scale(F,.5)))<0.))return 0;
   if(High(v)<1.8125||Low(F)>.3125)return 1;
   if(!(High(G)<.45))return 0;
   if(High(G)<-.45)return 1;
   ball ratio=shift(scale(shift(v,-2.375),.37),1.13);
   ball A=sum(F,neg(prod(ratio,G)));
   if(m<=69)return High(A)<0.;
   if(m>=73)return Low(A)>0.;
   if(!(Low(v)>2.25||High(F)<0.)||!(High(v)<2.5||Low(F)>0.))return 0;
   if(High(v)<2.25||Low(v)>2.5)return 1;
   if(!(blo>29./256||High(A)<0.)||!(bhi<30./256||Low(A)>0.))return 0;
   if(bhi<29./256||blo>30./256)return 1;
   if(!(Low(v)>2.34375||High(F)<0.)||!(High(v)<2.40625||Low(F)>0.))return 0;
   if(High(v)<2.34375||Low(v)>2.40625)return 1;
   return (xlo>=3.25&&xhi<=3.5&&lower>=16.&&upper<=16.25);
}
static int red(int m,double time,double step,const ball y[][M+1],ball B,double tail,double l,double r,int depth){
   ball u={(l+r)*.5,(r-l)*.5};
   ball k=eval(y[0],u,tail);
   if(lo(k)>0.||hi(k)<0.)return 1;
   ball v=eval(y[1],u,tail);
   if(hi(v)<0.||lo(v)>8.)return 1;
   ball F=shift(eval(y[2],u,tail),.5);
   if(m>=78&&lo(F)>0.)return 1;
   ball G=sum(eval(y[3],u,tail),B);
   ball pl=sum(prod(v,shift(scale(F,2),-1)),sum(G,scale(B,2)));
   if(Low(pl)>1.5)return 1;
   ball mi=sum(prod(v,shift(scale(F,2),1)),sum(G,scale(B,-2)));
   if(High(mi)<-1.5)return 1;
   if(pairtest(m,v,F,G,time+step*l,time+step*r))return 1;
   if(!depth)return 0;
   double t=(l+r)*.5;
   return red(m,time,step,y,B,tail,l,t,depth-1)&&red(m,time,step,y,B,tail,t,r,depth-1);
}
static int thirds(int m,double t,int hit,int seen,int i,int depth,int print){
   track *p=&path;
   if(depth>splitmax)splitmax=depth;
   if(depth>=79)return -5;
   for(;i<210;i++){
      if(++edges>16000)return -9;
      if(i>maxsteps)maxsteps=i;
      state s=get(p);
      if(print>0)printf("d%d i%d k%.5g v%.5g f%.5g g%.5g J%.5g %.5g r%.2g w%.2g %d%d\n",
            depth,i,s.k.c,s.v.c,s.f.c,s.g.c,Low(s.pl),Low(s.mi),norm4(p->r),norm4(p->w[0]),hit,seen);
      if(hi(s.k)<-.5)hit=seen=1;
      if(passage(seen,s))return 1;
      double R=mx(p->r[0],mx(.65*p->r[1],.42*p->r[2]));
      if((depth>0||(s.g.c>1.65&&FA(s.k.c)<.5&&FA(s.v.c)<.68))&&
            R>(FA(s.k.c)<.61&&s.g.c>1.2?.024:.075)){
         if(norm4(p->w[0])<.20*R||R>.17)return -4;
         grows++;
         save(backup+depth,p);
         if(!reslice(p,-1))return -6;
         int z=thirds(m,t,hit,seen,i,depth+1,print);
         if(z<0)return z;
         save(p,backup+depth);
         if(!reslice(p,1))return -8;
         return thirds(m,t,hit,seen,i,depth+1,print);
      }
      double H=chooseH(p);
      while(!expand(p,H,0)){if(H<=.03125)return -1;H*=.5;}
      ball y[4][M+1];series(y[0],p,0);
      ball k=eval(y[0],(ball){.5,.5},p->tail);
      if(!(lo(k)>-.5))hit=1;
      if(hit&&!(lo(k)>0.||hi(k)<0.)){
           for(int j=1;j<4;j++)series(y[j],p,j);
           if(!red(m,t,H,y,s.B,p->tail,0.,1.,9))return -2;
      }
      advance(p);t+=H;
   }
   return -3;
}
typedef struct {ball y[4][M+1],d[2][4][M+1];double tail;int ready;} enclosure;
static void slopes(const track *p,enclosure *e){
    for(int j=0;j<4;j++)for(int i=0;i<=M;i++){
        jet a=p->yT[j][i];double z=a.e+ED*a.b+TZ;
        for(int l=2;l<p->n;l++)z+=FA(dot(a.q,p->w[l]));
        double err=2*z*(1+0x1p-40)+TZ;
        e->d[0][j][i]=box(dot(a.q,p->w[0]),err);
        e->d[1][j][i]=box(dot(a.q,p->w[1])+a.a,err);
    }
    e->ready=1;
}

static int project(const track *p,enclosure *e,ball u,ball v,ball f){
    /* At k=0, time derivatives of v,F,G are F,-b,1/2. */
    if(!e->ready)slopes(p,e);
    ball B=box(p->B.x,p->B.b);
    for(int q=0;q<2;q++){
       double er=UP*2*e->tail;
       ball dk=eval(e->d[q][0],u,er),dv=eval(e->d[q][1],u,er);
       ball df=eval(e->d[q][2],u,er),dg=shift(eval(e->d[q][3],u,er),q?p->B.a:0.);
       ball x=sum(prod(neg(v),dv),prod(f,dk)),
            y=sum(prod(neg(v),df),neg(prod(B,dk))),
            z=sum(prod(neg(v),dg),scale(dk,.5));
       if(q==0&&!(Low(x)>0.))return 0;
       if(q?!(High(y)<0.):!(Low(y)>0.))return 0;
       if(!(Low(z)>0.))return 0;
    }
    return 1;
}
static int pin;
static int section(track *p,enclosure *e,double l,double r,int depth){
    ball u={(l+r)*.5,(r-l)*.5};
    ball k=eval(e->y[0],u,e->tail);
    if(lo(k)>0.||hi(k)<0.)return 1;
    ball v=eval(e->y[1],u,e->tail),f=shift(eval(e->y[2],u,e->tail),.5);
    if(pin){
        ball g=sum(eval(e->y[3],u,e->tail),box(p->B.x,p->B.b));
        if(pin==1&&Low(g)>0.)return 1;
        if(pin==2&&High(g)<0.)return 1;
        if(pin==3&&High(f)<0.)return 1;
        if(pin==4&&Low(f)>0.)return 1;
        if(pin==5&&Low(v)>2.377541&&High(v)<2.377542)return 1;
        if(!depth)printf("pin %d v %.13g %.5g f %.13g %.5g g %.13g %.5g\n",pin,v.c,v.r,f.c,f.r,g.c,g.r);
    }else if(project(p,e,u,v,f))return 1;
    if(!depth)return 0;
    double mid=(l+r)*.5;
    return section(p,e,l,mid,depth-1)&&section(p,e,mid,r,depth-1);
}
static int chart(int debug){
    track *p=&path;
    double t=0.;
    for(int i=0;i<150;i++){
       if(i>maxsteps)maxsteps=i;
       state s=get(p);
       if(debug&&i>53)printf("%d x%.6g k%.7g v%.7g p%.7g g%.7g r%.4g\n",i,t,s.k.c,s.v.c,s.f.c,s.g.c,s.k.r);
       if(t==16.&&!(hi(s.k)<0.))return -4;
       if(t==16.25)return lo(s.k)>0.?3:-5;
       double H=chooseH(p);
       if(t<16.&&t+H>16.)H=16.-t;
       if(t+H>16.25)H=16.25-t;
       if(pin&&t<13.25&&t+H>13.25)H=13.25-t;
       if(pin&&t<14.&&t+H>14.)H=14.-t;
       if(pin&&t==14.&&!(hi(s.k)<-.5))return -11;
       while(!expand(p,H,0)){if(H<=.03125)return -6;H*=.5;}
       if(pin&&t<16.){
           int j=t>=13.25&&t<14.;
           ball y[M+1];series(y,p,j);
           for(int k=0;k<4;k++){
              ball w=eval(y,(ball){(2*k+1)/8.,.125},p->tail);
              if(t<13.25?!(lo(w)>0.):!(hi(w)<0.))return -12;
           }
       }
       if(t>=16.){
           enclosure e;e.tail=p->tail;e.ready=0;
           for(int j=0;j<4;j++)series(e.y[j],p,j);
           if(!(lo(eval(e.y[1],(ball){.5,.5},p->tail))>1.))return -8;
           if(!section(p,&e,0.,1.,pin?29:8))return -9;
       }
       advance(p);t+=H;
    }
    return -10;
}

static int pinpoints(void){
    double x=28738814186.*0x1p-33,y=988145814.*0x1p-33,dy=0x1p-26,dx=4*dy;
    for(pin=1;pin<=5;pin++){
        double u[5]={x-dx,x+dx,x-dx,x+dx,x},v[5]={y+dy,y-dy,y-dy,y+dy,y};
        check(start(&path,71,u[pin-1],v[pin-1],pin==5?dx:0.,pin==5?dy:0.));
        int z=chart(0);
        if(z<0){printf("pin %d status %d\n",pin,z);return 0;}
    }
    return 1;
}
static int testbox(int test,int m,double x,double y,double rx,double ry,int depth){
   if(++nodes>900000){printf("cap %.12g %.12g %.3g %.3g\n",x,y,rx,ry);return 0;}
   if(depth>deepest)deepest=depth;
   track*p=&path;
   xlo=x-rx;xhi=x+rx;blo=y-ry;bhi=y+ry;
   int disk=test;
   double a=disk?2.:1.;
   int init=start(p,m,x,y,a*rx,a*ry),s=-5;
   if(init){
       edges=0; s=test?chart(0):thirds(m,0.,0,0,0,0,0);
       if(s>0){leaves++;return 1;}
   }
   if(depth>=50||rx<0x1p-35||ry<0x1p-35){
       printf("undecided test %d m %d x %.15g y %.15g dx %.7g dy %.7g status %d\n",test,m,x,y,rx,ry,s);
       if(init){
           check(start(p,m,x,y,a*rx,a*ry));
           edges=0;if(test)chart(1);else thirds(m,0.,0,0,0,0,1);
       }
       return 0;
   }
   int split=rx>6.*ry;
   if(init&&rx<200.*ry&&ry<20.*rx){
       double w0=norm4(p->w[0]),w1=norm4(p->w[1]);
       split=w0+rx*.12>w1+ry*.4;
   }
   if(split)return testbox(test,m,x-rx*.5,y,rx*.5,ry,depth+1)&&
                   testbox(test,m,x+rx*.5,y,rx*.5,ry,depth+1);
   return testbox(test,m,x,y-ry*.5,rx,ry*.5,depth+1)&&
          testbox(test,m,x,y+ry*.5,rx,ry*.5,depth+1);
}


int main(int argc,char**argv){
    readfile();
    if(argc==1){check(pinpoints());printf("corners, three zeros and slope verified\n");return 0;}
    check(argc==4||argc==5);
    int m=atoi(argv[1]);
    double y=m>=224?(2*(m-224)+65)/128.:(2*m-127)/128.,ry=1./128;
    int a=atoi(argv[2]),b=atoi(argv[3]);
    check((m==56||(64<=m&&m<96)||(224<=m&&m<352))&&0<=a&&a<b&&b<=51);
    int d=argc==5;
    if(d){check(m==71&&26<=a&&b<=28);y=59./512;ry=1./512;}
    for(int i=a;i<b;i++){
        if(!testbox(d,m,(2*i+1)/16.,y,.0625,ry,0))return 1;
    }
    printf("%d %d %d %lld %lld %d %lld %d %lld %d\n",m,a,b,nodes,leaves,deepest,steps,maxsteps,grows,splitmax);
    return 0;
}
