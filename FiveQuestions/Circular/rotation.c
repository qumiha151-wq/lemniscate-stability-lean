#include "rays.h"
/* Lower bound for the raw cost on the current step. Stop if a positive
   sample could follow a negative one, unless the target was met earlier. */
static int action(track *p,double *D,int *hit,int both){
    ball a[M+1];series(a,p,0);
    for(int j=0;j<4;j++){
       ball k=eval(a,(ball){(2*j+1)/8.,.125},p->tail);
       if(both){
          if(!(lo(k)>-.5))*hit=1;
          if(*hit&&!(hi(k)<.5))return 0;
       }
       double d=dist(k,1.);
       *D=(*D+(p->H/4.)*d*d)*(1.-0x1p-42);
    }
    return 1;
}
static int branch(int m,int both,double D,int hit,int i,int depth,int print,int cap){
    track *p=&path;
    if(depth>splitmax)splitmax=depth;
    if(depth>=80)return -5;
    for(;i<295;i++){
        if(++edges>cap)return -9;
        if(i>maxsteps)maxsteps=i;
        state s=get(p);
        double l=mx(0.,Low(s.D)),u=High(s.D),P=Low(s.pl);
        if(print>0)printf("d%d i%d k %.5g v %.5g f %.5g g %.5g D %.5g P %.5g r %.3g W %.3g\n",
           depth,i,s.k.c,s.v.c,s.f.c,s.g.c,D,P,norm4(p->r),norm4(p->w[0]));
        if(!both){
           if(High(s.k)<-10.75||D*SQRT(l)>20.+1e-8||
              l*l*D+P*.2>20.*u*SQRT(u)+1e-8)return 1;
        }else{
           if(D>10.+1e-8)return 1;
        }
        double Mx=mx(p->r[0],mx(.7*p->r[1],.42*p->r[2]));
        double rad=(FA(s.k.c)<.6&&s.g.c>1.7?.028:(both?.09:.075));
        if(Mx>rad){
            if(norm4(p->w[0])<.23*Mx)return -4;
            grows++;
            save(backup+depth,p);
            if(!reslice(p,-1))return -6;
            int z=branch(m,both,D,hit,i,depth+1,print,cap);
            if(z<0)return z;
            save(p,backup+depth);
            if(!reslice(p,1))return -8;
            return branch(m,both,D,hit,i,depth+1,print,cap);
        }
        double H=chooseH(p);
        while(!expand(p,H,m>=96)){if(H<=.03125)return -1;H*=.5;}
        if(!action(p,&D,&hit,both))return -2;
        advance(p);
    }
    return -3;
}
static int cshot(track *p,int m,int both,int print){
   int hit=0;double D=0;
   for(int i=0;i<300;i++){
       if(i>maxsteps)maxsteps=i;
       state s=get(p);
       double l=mx(0.,Low(s.D)),u=High(s.D),P=Low(s.pl);
       if(!both){
           if(High(s.k)<-10.75)return 3;
           if(D*SQRT(l)>20.+1e-8)return 1;
           if(l*l*D+P*.2>20.*u*SQRT(u)+1e-8)return 2;
       }else{
           if(D>10.+1e-8)return 4;
       }
       if(s.g.c>1.65&&norm4(p->r)<.14&&FA(s.k.c)<.65&&FA(s.v.c)<.85){
           edges=0;
           save(backup+82,p);
           int z=branch(m,both,D,hit,i,0,print,20000);
           if(z>0)return 6;
           save(p,backup+82);stalls++;
           return z;
       }
       double H=chooseH(p);
       while(!expand(p,H,m>=96)){if(H<=.03125)return -1;H*=.5;}
       if(!action(p,&D,&hit,both))return -2;
       advance(p);
   }
   return -3;
}

/* 3: veto before return (no stationary test).
   4: pair at intermediate speed. 5: near-zero pair. 6: derivative chart. */
static inline ball plusc(ball x,double y){return sum(x,lone(y));}
static inline double psiupper(ball k,ball v){
    ball z=plusc(k,-1.);
    ball H=plusc(sq(plusc(k,1.)),1.+9./8./8.);
    /* (3/2) [ (v + (3/16)*(k-1))^2 +
                 (k-1)^2 *((k+1)^2/4+1/4+9/256) ] */
    ball J=sum(sq(sum(v,scale(z,3./16.))),scale(prod(sq(z),H),.25));
    return High(scale(J,1.5));
}
static inline double psilower(double level){
   double y=level-1.;
   return 1.5*y*y*((level+1.)*(level+1.)/4.+.25+9./256.)-1e-9;
}
static inline int veto(int m,state s,int safe){
    double w=High(s.D),D32=w*SQRT(w);
    if(High(s.k)<-.5&&Low(s.mi)>1.5*D32+1e-9)return 1;
    if(safe&&Low(s.mi)>1.5*D32+1e-9){
        if(Low(s.pl)>8.5*D32+1e-9)return 2;
        if(m<96&&High(s.k)<3.&&2*Low(s.pl)>6.+psiupper(s.k,neg(s.v))+1e-9)return 3;
    }
    return 0;
}
static inline int late(int m,state s){
   if(m<32||m>62)return 0;
   double a=1.625-High(s.B);
   return High(s.k)<-.5&&Low(s.k)>-a&&
      2*Low(s.mi)+psilower(a)>3.+psiupper(neg(s.k),s.v)+1e-9;
}

typedef struct {ball y[4][M+1],d[2][4][M+1];double tail;int ready;} enclosure;
static void slopes(const track *p,enclosure *e){
    for(int j=0;j<3;j++)for(int i=0;i<=M;i++){
        jet a=p->yT[j][i];double z=a.e+ED*a.b+TZ;
        for(int l=2;l<p->n;l++)z+=FA(dot(a.q,p->w[l]));
        double err=2*z*(1+0x1p-40)+TZ;
        e->d[0][j][i]=box(dot(a.q,p->w[0]),err);
        e->d[1][j][i]=box(dot(a.q,p->w[1])+a.a,err);
    }
    e->ready=1;
}
static int deriv(const track *p,enclosure *e,ball u,ball k,ball f,ball g){
    ball h=sum(f,scale(prod(k,prod(k,k)),-.5));
    if(!(Low(h)>.5))return 0;
    if(!e->ready)slopes(p,e);
    ball flow=sum(prod(k,g),neg(box(p->B.x,p->B.b)));
    for(int q=0;q<2;q++){
       double er=UP*2*e->tail;
       ball dk=eval(e->d[q][0],u,er),dv=eval(e->d[q][1],u,er),df=eval(e->d[q][2],u,er);
       ball x=prod(h,dk); /* v=0 at the stationary point */
       ball y=sum(prod(h,df),neg(prod(dv,flow)));
       ball P=sum(x,scale(y,-.1)),Q=sum(y,scale(x,.5));
       if(q?!(High(P)<0.):!(Low(P)>0.))return 0;
       if(!(High(Q)<0.))return 0;
    }
    return 1;
}
static int station(const track *p,enclosure *e,int m,int test,int centre,double l,double r,int depth){
    ball u={(l+r)*.5,(r-l)*.5};
    ball k=eval(e->y[0],u,e->tail);
    if(centre&&!(hi(k)<-.75))goto split;
    if(lo(k)>-.75)return 1;
    ball v=eval(e->y[1],u,e->tail);
    if(hi(v)<0.||lo(v)>0.)return 1;
    if(test==6&&!centre)goto split;
    ball B=box(p->B.x,p->B.b);
    ball f=plusc(eval(e->y[2],u,e->tail),.5),g=sum(eval(e->y[3],u,e->tail),B);
    if(test==5||test==6){
        if(!(High(sum(g,scale(B,2.5)))<(test==5?-.109375:.109375)))goto split;
        if(test==5||deriv(p,e,u,k,f,g))return 1;
    }else{
        /* A common separating graph in the stationary section */
        ball P=plusc(prod(f,plusc(prod(f,plusc(scale(f,.28),.14)),-.89)),-2.46);
        if(m<64){
            if(Low(k)>High(B)-1.625||Low(k)>High(P))return 1;
        }else if(High(k)<-1.625-High(B)&&High(k)<Low(P))return 1;
    }
split:
    if(!depth)return 0;
    double mid=(l+r)*.5;
    return station(p,e,m,test,centre,l,mid,depth-1)&&station(p,e,m,test,centre,mid,r,depth-1);
}

static int bbranch(int m,int test,int safe,int hit,int ok,double t,int i,int depth,int print){
    track *p=&path;
    if(depth>splitmax)splitmax=depth;
    if(depth>=80)return -5;
    for(;i<290;i++){
        if(++edges>25000)return -9;
        if(i>maxsteps)maxsteps=i;
        state s=get(p);
        if(print>0)printf("d%d t%.4g k %.5g v %.5g f %.5g g %.5g J %.5g %.5g r %.3g W %.3g %d%d%d\n",
           depth,t,s.k.c,s.v.c,s.f.c,s.g.c,Low(s.pl),Low(s.mi),norm4(p->r),norm4(p->w[0]),safe,hit,ok);
        if(hi(s.k)<-.5)hit=1;
        if(test!=6){
            int end=veto(m,s,safe||(ok&&test>=4));
            if(end)return end;
            if(test>=4&&ok&&hit&&Low(s.mi)>1.500000001)return 6;
            if(test==4&&ok&&late(m,s))return 4;
        }else if((t==14.&&!(hi(s.v)<0.))||(t==15.&&!(lo(s.v)>0.)))return -7;
        if(test>=4&&ok&&hit&&lo(s.k)>.5&&(test<6||t>=15.))return 5;
        double Mx=mx(p->r[0],mx(.7*p->r[1],.42*p->r[2]));
        int local=depth>0||(safe&&s.g.c>1.55&&FA(s.k.c)<.46&&FA(s.v.c)<.76&&test!=6);
        if(local&&Mx>(FA(s.k.c)<.61&&s.g.c>1.2?.026:.085)){
            if(norm4(p->w[0])<.20*Mx||Mx>.17)return -4;
            grows++;
            save(backup+depth,p);
            if(!reslice(p,-1))return -6;
            int z=bbranch(m,test,safe,hit,ok,t,i,depth+1,print);
            if(z<0)return z;
            save(p,backup+depth);
            if(!reslice(p,1))return -8;
            return bbranch(m,test,safe,hit,ok,t,i,depth+1,print);
        }
        double H=chooseH(p);
        if(test==6){
            if(t<14.&&t+H>14.)H=14.-t;
            if(t<15.&&t+H>15.)H=15.-t;
        }
        while(!expand(p,H,m>=96)){if(H<=.03125)return -1;H*=.5;}
        enclosure e;e.tail=p->tail;e.ready=0;
        if((test>=4&&ok)||safe){
            series(e.y[0],p,0);
            ball k=eval(e.y[0],(ball){.5,.5},e.tail);
            if(!(lo(k)>-.5))safe=0;
            int centre=test==6&&t>=14.&&t<15.;
            if(test>=4&&ok&&(centre||!(lo(k)>-.75))){
               for(int j=1;j<=3;j++)series(e.y[j],p,j);
               if(!station(p,&e,m,test,centre,0.,1.,7)){
                  if(print)printf("station rejection %.5g\n",t);
                  if(test==6)return -10;
                  ok=0;
               }
            }
        }
        advance(p);t+=H;
    }
    return -3;
}
static int bcheck(int m,int test,int print){
   edges=0;
   return bbranch(m,test,1,0,1,0.,0,0,print);
}

#ifndef LIM
#define LIM 10000000
#endif
static int testbox(int test,int m,double x,double y,double rx,double ry,int depth){
   if(++nodes>LIM){printf("cap %.12g %.12g %.3g %.3g\n",x,y,rx,ry);return 0;}
   if(depth>deepest)deepest=depth;
   track*p=&path;
   int disk=test==6;
   double a=disk?2.:1.;
   int init=start(p,m,x,y,a*rx,a*ry),s=-5;
   if(init){
       s=test<=2?cshot(p,m,test==1,0):bcheck(m,test,0);
       if(s>0){leaves++;return 1;}
   }
   if(depth>=50||rx<0x1p-35||ry<0x1p-35){
       printf("undecided test %d m %d x %.15g y %.15g dx %.7g dy %.7g status %d\n",test,m,x,y,rx,ry,s);
       if(init){
           check(start(p,m,x,y,a*rx,a*ry));
           if(test<=2)cshot(p,m,test==1,1);else bcheck(m,test,1);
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
static int testpatch(int test,int m,int a,int b){
   double y=m>=96?(2*(m-96)+1)/256.:(2*m-127)/128.;
   double ry=m>=96?1./256:1./128;
   for(int i=a;i<b;i++){
       if(!testbox(test==5&&i>=27&&i<47?6:test,m,(2*i+1)/16.,y,.0625,ry,0))return 0;
   }
   return 1;
}
int main(int argc,char**argv){
   check(argc==5);
   int test=atoi(argv[1]),m=atoi(argv[2]),j=atoi(argv[3]),k=atoi(argv[4]);
   check(test>=1&&test<=5&&m>=0&&m<224&&j>=0&&j<k&&k<=51);
   readfile();
   if(!testpatch(test,m,j,k))return 1;
   check(nodes==2*leaves-(k-j));
   printf("%d %d %d %d %lld %lld %d %lld %d %lld %d\n",
          test,m,j,k,nodes,leaves,deepest,steps,maxsteps,grows,splitmax);
   return 0;
}
