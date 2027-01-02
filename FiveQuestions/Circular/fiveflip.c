/* Five switches, at the rate opposite to that of a single switch. */
#define LONG_FLIGHT
#include "rays.h"
static inline ball shift(ball a,double v){return sum(a,lone(v));}
static double boundPsi(ball k,ball v){
    ball h=shift(k,-1.);
    return High(sum(sq(sum(v,scale(h,.125))),
          scale(prod(sq(h),shift(sq(shift(k,1.)),1.+1./16.)),.25)));
}
static int passage(int seen,state s){
   if(seen>=3)return 1;
   double q=2*Low(s.pl)+8*Low(s.B)-boundPsi(s.k,neg(s.v))-1e-8;
   double r=2*Low(s.mi)+8*Low(s.B)-boundPsi(neg(s.k),s.v)-1e-8;
   int first=seen>0||High(s.k)<-.5||Low(s.pl)>64.||(High(s.k)<6.&&q>63.);
   int second=seen>1||Low(s.k)>.5||Low(s.mi)>40.||(Low(s.k)>-6.&&r>40.);
   int third=High(s.k)<-.5||Low(s.pl)>23.||(High(s.k)<6.&&q>22.);
   return first&&second&&third;
}
static int red(const ball y[][M+1],ball B,double tail,double l,double r,int depth){
   ball u={(l+r)*.5,(r-l)*.5};
   ball k=eval(y[0],u,tail);
   if(lo(k)>0.||hi(k)<0.)return 1;
   ball v=eval(y[1],u,tail);
   if(lo(v)>0.||hi(v)<-12.)return 1;
   ball F=shift(eval(y[2],u,tail),.5);
   ball G=sum(eval(y[3],u,tail),B);
   if(Low(sum(G,scale(F,-.5)))>0.)return 1;
   if(Low(sum(prod(v,shift(scale(F,2),-1)),sum(G,scale(B,-2))))>23.)return 1;
   if(!depth)return 0;
   double t=(l+r)*.5;
   return red(y,B,tail,l,t,depth-1)&&red(y,B,tail,t,r,depth-1);
}
static int fifths(int hit,int seen,int i,int depth,int print){
   track *p=&path;
   if(depth>splitmax)splitmax=depth;
   if(depth>=340)return -5;
   for(;i<590;i++){
      if(++edges>110000)return -9;
      if(i>maxsteps)maxsteps=i;
      state s=get(p);
      if(print>0&&i>40)printf("d%d i%d k%.5g v%.5g f%.5g g%.5g J%.5g %.5g r%.2g w%.2g %d%d\n",
            depth,i,s.k.c,s.v.c,s.f.c,s.g.c,Low(s.pl),Low(s.mi),norm4(p->r),norm4(p->w[0]),hit,seen);
      if(seen%2?lo(s.k)>.5:hi(s.k)<-.5)seen++;
      if(passage(seen,s))return 1;
      double R=mx(p->r[0],mx(.65*p->r[1],.42*p->r[2]));
      if((depth>0||(s.g.c>1.65&&FA(s.k.c)<.5&&FA(s.v.c)<.68))&&
            R>(FA(s.k.c)<.61&&s.g.c>1.2?.024:.075)){
         if(R>.17)return -4;
         grows++;
         save(backup+depth,p);
         if(!reslice(p,-1))return -6;
         int z=fifths(hit,seen,i,depth+1,print);
         if(z<0)return z;
         save(p,backup+depth);
         if(!reslice(p,1))return -8;
         return fifths(hit,seen,i,depth+1,print);
      }
      double H=FA(s.k.c)<1.5&&FA(s.g.c)<32.?.25:chooseH(p);
      while(!expand(p,H,0)){if(H<=.03125)return -1;H*=.5;}
      ball y[4][M+1];series(y[0],p,0);
      ball k=eval(y[0],(ball){.5,.5},p->tail);
      if(hit==0&&!(lo(k)>-.5))hit=1;
      if(hit==1&&!(hi(k)<.5))hit=2;
      if(hit==2&&!(lo(k)>0.||hi(k)<0.)){
           for(int j=1;j<4;j++)series(y[j],p,j);
           if(!red(y,s.B,p->tail,0.,1.,9))return -2;
      }
      advance(p);
   }
   return -3;
}
static int testbox(int test,int m,double x,double y,double rx,double ry,int depth){
   if(++nodes>900000){printf("cap %.12g %.12g %.3g %.3g\n",x,y,rx,ry);return 0;}
   if(depth>deepest)deepest=depth;
   track*p=&path;

   int init=start(p,m,x,y,rx,ry),s=-5;
   if(init){
       edges=0; s=fifths(0,0,0,0,0);
       if(s>0){leaves++;return 1;}
   }
   if(depth>=50||rx<0x1p-35||ry<0x1p-35){
       printf("undecided test %d m %d x %.15g y %.15g dx %.7g dy %.7g status %d\n",test,m,x,y,rx,ry,s);
       if(init){
           check(start(p,m,x,y,rx,ry));
           edges=0;fifths(0,0,0,0,1);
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
    check(argc==4&&atoi(argv[1])==81);
    int a=atoi(argv[2]),b=atoi(argv[3]);
    double y=2404707666.*0x1p-33,ry=0x1p-24;
    check(0<=a&&a<b&&b<=51);
    for(int i=a;i<b;i++){
        if(!testbox(0,81,(2*i+1)/16.,y,.0625,ry,0))return 1;
    }
    printf("%d %d %d %lld %lld %d %lld %d %lld %d\n",81,a,b,nodes,leaves,deepest,steps,maxsteps,grows,splitmax);
    return 0;
}
