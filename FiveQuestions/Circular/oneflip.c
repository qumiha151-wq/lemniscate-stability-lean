/* Oppositely directed circular ends with one change of sign at half height. */
#define KEEP_COLUMNS
#include "rays.h"
static inline ball shift(ball a,double v){return sum(a,lone(v));}
static int local(int m,int inner,const ball *k,const ball *v,const ball *p,const ball *g,
                 ball d,ball B,double tail,double a,double b,int depth){
    ball u={(a+b)*.5,(b-a)*.5};
    ball K=eval(k,u,tail);
    if(lo(K)>0.||hi(K)<0.)return 1;
    ball W=eval(v,u,tail);
    if(lo(W)>0.)return 1;
    ball F=sum(eval(p,u,tail),scale(d,.5)),G=sum(B,prod(d,eval(g,u,tail)));
    if(Low(sum(sum(prod(W,F),scale(G,.5)),B))>0.)return 1;
    if(m>=96){
        if(High(G)<0.)return 1;
    }else if(m>=47){
        if(Low(sum(G,scale(F,-.5)))>0.)return 1;
    }else if(m<=44){
        ball t=shift(scale(W,.25),13./16.);
        if(High(sum(G,neg(prod(t,F))))<0.)return 1;
    }else{
        ball y=shift(sum(W,scale(B,-27./32.)),33./32.);
        if((Low(y)>-.03125||High(F)<0.)&&(High(y)<.03125||Low(F)>0.)&&
           (inner||High(y)<-.03125||Low(y)>.03125))return 1;
    }
    if(!depth)return 0;
    double c=(a+b)*.5;
    return local(m,inner,k,v,p,g,d,B,tail,a,c,depth-1)&&
           local(m,inner,k,v,p,g,d,B,tail,c,b,depth-1);
}
static int sector(int m,int inner,int debug){
    track *p=&path;
    for(int i=0;i<200;i++){
        if(i>maxsteps)maxsteps=i;
        state s=get(p);
        double r=High(s.D);
        if(debug&&i>25)printf("%d k%.7g v%.7g p%.7g g%.7g r%.4g J%.4g\n",
           i,s.k.c,s.v.c,s.f.c,s.g.c,s.k.r,Low(s.pl));
        if(hi(s.k)<-.5)return 1;
        if(Low(s.pl)>-4*Low(s.B)+1.5*r*SQRT(r)+1e-9)return 2;
        double H=chooseH(p);
        while(!expand(p,H,m>=96)){if(H<=.03125)return -1;H*=.5;}
        ball y[4][M+1];
        series(y[0],p,0);ball K=eval(y[0],(ball){.5,.5},p->tail);
        if(!(lo(K)>0.||hi(K)<0.)){
            for(int j=1;j<4;j++)series(y[j],p,j);
            if(!local(m,inner,y[0],y[1],y[2],y[3],s.D,s.B,p->tail,0.,1.,9))return -2;
        }
        advance(p);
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
            z=sum(prod(neg(v),dg),scale(dk,.5)),H=sum(z,scale(y,-.675));
       if(q==0&&!(Low(x)>0.))return 0;
       if(!(Low(y)>0.))return 0;
       if(q?!(Low(H)>0.):!(High(H)<0.))return 0;
    }
    return 1;
}
static int section(track *p,enclosure *e,int pin,double l,double r,int depth){
    ball u={(l+r)*.5,(r-l)*.5};
    ball k=eval(e->y[0],u,e->tail);
    if(lo(k)>0.||hi(k)<0.)return 1;
    ball v=eval(e->y[1],u,e->tail),f=shift(eval(e->y[2],u,e->tail),.5);
    if(!pin){
       if(project(p,e,u,v,f))return 1;
    }else{
       ball g=sum(eval(e->y[3],u,e->tail),box(p->B.x,p->B.b)),H=sum(g,scale(f,-.675));
       if(pin==1&&High(f)<0.&&Low(H)>0.)return 1;
       if(pin==2&&Low(f)>0.&&High(H)<0.)return 1;
       if(pin==4&&High(H)<0.)return 1;
       if(pin==5&&Low(H)>0.)return 1;
       if(pin==3&&Low(v)>-1.26736&&High(v)<-1.26735)return 1;
    }
    if(!depth){
        ball gtemp=eval(e->y[3],u,e->tail); if(pin)printf("pin %d k %.10g %.3g v %.10g %.3g f %.10g %.3g g %.10g %.3g\n",
           pin,k.c,k.r,v.c,v.r,f.c,f.r,gtemp.c,gtemp.r);
        return 0;
    }
    double mid=(l+r)*.5;
    return section(p,e,pin,l,mid,depth-1)&&section(p,e,pin,mid,r,depth-1);
}
static int chart(int pin,int debug){
    track *p=&path;
    double t=0.;
    for(int i=0;i<150;i++){
       if(i>maxsteps)maxsteps=i;
       state s=get(p);
       if(debug&&i>37)printf("%d x%.6g k%.7g v%.7g p%.7g g%.7g r%.4g\n",i,t,s.k.c,s.v.c,s.f.c,s.g.c,s.k.r);
       if(t==12.&&!(hi(s.k)<0.))return -4;
       if(t==12.5)return hi(s.k)<-.5?3:-5;
       double H=chooseH(p);
       if(t<11.5&&t+H>11.5)H=11.5-t;
       if(t<12.&&t+H>12.)H=12.-t;
       if(t+H>12.5)H=12.5-t;
       while(!expand(p,H,0)){if(H<=.03125)return -6;H*=.5;}
       enclosure e;e.tail=p->tail;e.ready=0;
       series(e.y[0],p,0);
       if(t<11.5){
           for(int j=0;j<4;j++)
               if(!(lo(eval(e.y[0],(ball){(2*j+1)/8.,.125},p->tail))>0.))return -7;
       }else{
           for(int j=1;j<4;j++)series(e.y[j],p,j);
           if(!(hi(eval(e.y[1],(ball){.5,.5},p->tail))<-.5))return -8;
           if(t<12.&&!section(p,&e,pin,0.,1.,pin?28:8))return -9;
       }
       advance(p);t+=H;
    }
    return -10;
}
static int testbox(int test,int m,double x,double y,double rx,double ry,int depth){
   if(++nodes>500000){printf("cap %.12g %.12g %.3g %.3g\n",x,y,rx,ry);return 0;}
   if(depth>deepest)deepest=depth;
   track*p=&path;
   int disk=test==2;
   double a=disk?2.:1.;
   int init=start(p,m,x,y,a*rx,a*ry),s=-5;
   if(init){
       s=test==2?chart(0,0):sector(m,test,0);
       if(s>0){leaves++;return 1;}
   }
   if(depth>=50||rx<0x1p-35||ry<0x1p-35){
       printf("undecided test %d m %d x %.15g y %.15g dx %.7g dy %.7g status %d\n",test,m,x,y,rx,ry,s);
       if(init){
           check(start(p,m,x,y,a*rx,a*ry));
           if(test==2)chart(0,1);else sector(m,test,1);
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

static int pinpoints(void){
   double x=51092832159.*0x1p-33,y=-2404707666.*0x1p-33,dy=0x1p-24,dx=7*dy;
   check(start(&path,46,x-dx,y+dy,0.,0.));
   if(chart(1,0)<0)return 0;
   check(start(&path,46,x+dx,y-dy,0.,0.));
   if(chart(2,0)<0)return 0;
   check(start(&path,46,x-dx,y-dy,0.,0.));
   if(chart(4,0)<0)return 0;
   check(start(&path,46,x+dx,y+dy,0.,0.));
   if(chart(5,0)<0)return 0;
   check(start(&path,46,x,y,dx,dy));
   if(chart(3,0)<0)return 0;
   return 1;
}
int main(int argc,char**argv){
    readfile();
    if(argc==1){check(pinpoints());printf("corners and slope verified\n");return 0;}
    check(argc==4);
    int m=atoi(argv[1]),a=atoi(argv[2]),b=atoi(argv[3]);
    double y=m>=96?(2*(m-96)+1)/256.:(2*m-127)/128.;
    double ry=m>=96?1./256:1./128;
    check(((m>=0&&m<64)||(m>=96&&m<224))&&16<=a&&a<b&&b<=67);
    for(int i=a;i<b;i++){
        int test=(m==45||m==46)&&(45<=i&&i<50);
        if(!testbox(test,m,(2*i+1)/16.,y,.0625,ry,0))return 1;
        if(test&&!testbox(2,m,(2*i+1)/16.,y,.0625,ry,0))return 1;
    }
    printf("%d %d %d %lld %lld %d %lld %d\n",m,a,b,nodes,leaves,deepest,steps,maxsteps);
    return 0;
}
