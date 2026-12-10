/* Two-parameter centered return enclosure. The four physical coordinates
   are (k,v,P,Q); normalized time is u=HS*(s-s_j). */
#define main pure_program
#include "enclose.c"
#undef main
typedef struct { Z x[3][4]; } Family;
typedef struct { Box state[4],delta[2][4]; } Tubes;
static int central_box, fails, passes, calls, maxdepth;
static Z narrow;
static W minw(W a,W b){return a<b?a:b;}
static W maxw(W a,W b){return a>b?a:b;}
static Z floor_signed(W v,Z den){return v<0?-ceilp(-v,den):cast(v/den);}
static Z ceil_signed(W v,Z den){return -floor_signed(-v,den);}
static Box times(Box x,Box y){
  W a=(W)x.lo*y.lo,b=(W)x.lo*y.hi,c=(W)x.hi*y.lo,d=(W)x.hi*y.hi;
  return (Box){floor_signed(minw(minw(a,b),minw(c,d)),F),ceil_signed(maxw(maxw(a,b),maxw(c,d)),F)};
}
static Box tube2(Poly p,Z offset){Poly zero={0};return tube(p,zero,offset);}
static Z scale2(Z x,int i,int factor){return i==0?x:(i==1?2*x:ceilp(x,factor));}
static Z zero_dist(Box x){return excludes(x)?mn(ab(x.lo),ab(x.hi)):0;}
static Z residual_norm(Z x[4],int wt){return x[0]+ceilp(x[1],2)+wt*(x[2]+x[3]);}
static Z accumulation(Z old,Z residual,Z mu){return ceilp((W)(old+residual)*HS*F,HS*F-mu);}

/* Center plus independent affine slope and pitch coefficients. */
static int family_step(Family *x,Z b,Z wb,int wt,Z *rad,Z sensitivity[2],Tubes *tube_out){
  Poly A[3][4]={0},sq={0};
  Z max_b=ab(b)+wb,boot=central_box?F/16:F/4;
  for(int r=0;r<3;r++)for(int i=0;i<4;i++)A[r][i].x[0]=x->x[r][i];
  for(int n=0;n<N;n++){
    for(int r=0;r<3;r++)for(int i=0;i<4;i++)if(mass(A[r][i],n)>(r?4:(i==1?24:16))*F)return 0;
    sq.x[n]=coefficient(A[0],n,A[0],n,n);
    for(int r=0;r<3;r++){
      Poly *p=A[r];
      Z div=HS*(n+1),cub=coefficient(&sq,n,p,n,n)*(r?3:1);
      Z rhs=-cub-2*p[2].x[n]-2*cast((W)b*p[3].x[n]/F);
      if(r==2)rhs-=2*cast((W)wb*A[0][3].x[n]/F);
      p[0].x[n+1]=p[1].x[n]/div;
      p[1].x[n+1]=rhs/(2*div);
      Z pflow=-coefficient(A[0],n,p+3,n,n),qflow=coefficient(A[0],n,p+2,n,n);
      if(r){pflow-=coefficient(p,n,A[0]+3,n,n);qflow+=coefficient(p,n,A[0]+2,n,n);}
      if(!r&&!n)qflow+=F;
      p[2].x[n+1]=pflow/div;
      p[3].x[n+1]=qflow/div;
    }
  }
  Z norm[3][4],spread[4],raw[4]={0},partial[2][4]={0};
  for(int r=0;r<3;r++)for(int i=0;i<4;i++){
    norm[r][i]=mass(A[r][i],N);
    if(norm[r][i]>(r?4:(i==1?24:16))*F)return 0;
  }
  for(int i=0;i<4;i++)spread[i]=norm[1][i]+norm[2][i];
  sq=prod(A[0][0],N,A[0][0],N);
  for(int r=0;r<3;r++){
    Z rr[4];for(int i=0;i<4;i++)rr[i]=1024+128;
    Poly *p=A[r],cub=prod(sq,2*N,p[0],N);
    rr[0]+=ceilp(ab(p[1].x[N]),HS);
    rr[1]+=ceilp(ab(p[2].x[N])+mulup(ab(b),ab(p[3].x[N]))+
                 (r==2?mulup(wb,ab(A[0][3].x[N])):0),HS);
    for(int n=N;n<=3*N;n++)rr[1]+=ceilp((r?3:1)*ab(cub.x[n]),2*HS);
    for(int i=2;i<4;i++){
      int j=5-i;
      Poly u=prod(A[0][0],N,p[j],N),v={0};
      if(r)v=prod(p[0],N,A[0][j],N);
      for(int n=N;n<=2*N;n++)rr[i]+=ceilp(ab(u.x[n])+ab(v.x[n]),HS);
    }
    for(int i=0;i<4;i++){raw[i]+=rr[i];if(r)partial[r-1][i]=rr[i];}
  }
  Z dk=spread[0],dq=spread[3],dp=spread[2],ck=norm[0][0];
  raw[1]+=ceilp(ceilp((W)mulup(dk,dk)*(3*ck+dk),2*F)+mulup(wb,dq),HS);
  raw[2]+=ceilp(mulup(dk,dq),HS);raw[3]+=ceilp(mulup(dk,dp),HS);
  Box k=tube2(A[0][0],dk+boot),p=tube2(A[0][2],dp+scale2(boot,2,wt)),q=tube2(A[0][3],dq+scale2(boot,3,wt));
  Z high=ceilp((W)3*size(k)*size(k),8*F),low=cast((W)3*zero_dist(k)*zero_dist(k)/(8*F));
  Z stiff=mx(ab(F-high),ab(F-low));
  /* Weighted norm (k,v/2,wt*P,wt*Q). */
  Z kv=stiff,kp=ceilp(wt*size(q),2),kq=ceilp(wt*size(p),2);
  Z vp=ceilp(F,4*wt),vq=ceilp(max_b,4*wt);
  Z mu=mx(mx(kv+kp+kq,kv+vp+vq),mx(kp+vp,kq+vq));
  if(mu>=HS*F)return 0;
  Z next=accumulation(*rad,residual_norm(raw,wt),mu);
  if(next>=boot)return 0;
  *rad=next;
  for(int i=0;i<4;i++)tube_out->state[i]=tube2(A[0][i],spread[i]+scale2(next,i,wt));
  if(central_box){
    Z ek=dk+next,ep=dp+scale2(next,2,wt),eq=dq+scale2(next,3,wt);
    for(int r=1;r<3;r++){
      Z *err=partial[r-1],*d=norm[r];
      Z vv=ceilp((W)3*mulup(mulup(ek,2*ck+ek),d[0]),2)+mulup(wb,d[3]);
      if(r==2)vv+=mulup(wb,eq);
      err[1]+=ceilp(vv,HS);
      err[2]+=ceilp(mulup(eq,d[0])+mulup(ek,d[3]),HS);
      err[3]+=ceilp(mulup(ep,d[0])+mulup(ek,d[2]),HS);
      sensitivity[r-1]=accumulation(sensitivity[r-1],residual_norm(err,wt),mu);
      if(sensitivity[r-1]>=F)return 0;
      for(int i=0;i<4;i++)tube_out->delta[r-1][i]=tube2(A[r][i],scale2(sensitivity[r-1],i,wt));
    }
  }
  for(int r=0;r<3;r++)for(int i=0;i<4;i++){
    x->x[r][i]=0;for(int n=0;n<=N;n++)x->x[r][i]+=A[r][i].x[n];
  }
  return 1;
}

static int family_cell(Z l,Z u,Z c,Z e){
  Family x={0};Z m=(l+u)/2,w=(u-l)/2,b=(c+e)/2,wb=(e-c)/2;
  assert(m-w==l&&m+w==u&&b-wb==c&&b+wb==e);
  x.x[0][1]=m;x.x[1][1]=w;
  Z rad=0,ds[2]={0,0},ener=0,force=0;
  int wt=mx(ab(c),ab(e))>8*F?2:1;
  for(int n=0;n<576;n++){
    if((10*ener>81*F||20*force>81*F)&&(!central_box||n>=560))return 1;
    Tubes info;if(!family_step(&x,b,wb,wt,&rad,ds,&info))return 0;
    Box *a=info.state,tq=times((Box){c,e},a[3]);
    Z fmin=zero_dist((Box){-a[2].hi-tq.hi,-a[2].lo-tq.lo});
    Z kmin=zero_dist(a[0]);ener+=cast((W)kmin*kmin/(HS*F));force+=cast((W)fmin*fmin/(HS*F));
    if(n>=447&&(!central_box||n<552||n>=560)){
      if(!excludes(a[0])&&!excludes(a[2])&&!excludes(a[3]))return 0;
    }
    if(central_box){
      Z sk=ab(x.x[1][0])+ab(x.x[2][0])+rad;
      if(n==551&&x.x[0][0]-sk<=0)return 0;
      if(n==559&&x.x[0][0]+sk>=0)return 0;
      if(n>=552&&n<560){
        if(a[1].hi>=0||info.delta[0][2].hi>=0||info.delta[1][2].lo<=0)return 0;
        for(int r=0;r<2;r++)if(times(info.delta[r][3],a[1]).hi-info.delta[r][0].lo>=0)return 0;
      }
    }
    if(!central_box){
      Z until=F*(575-n)/HS;
      if(zero_dist(a[2])>until||zero_dist(a[3])>until)return 1;
    }
  }
  return 1;
}
static void tree2(Z l,Z u,Z c,Z e,int depth){
  calls++;
  if(family_cell(l,u,c,e)){passes++;return;}
  if(depth>=maxdepth){fails++;if(fails<=4)printf("undecided %.8f %.8f %.8f %.8f\n",(double)l/F,(double)u/F,(double)c/F,(double)e/F);return;}
  if(u-l>=e-c){Z m=(l+u)/2;tree2(l,m,c,e,depth+1);tree2(m,u,c,e,depth+1);}
  else {Z m=(c+e)/2;tree2(l,u,c,m,depth+1);tree2(l,u,m,e,depth+1);}
}
int main(int argc,char **argv){
  if(argc<6||argc>7)return 2;
  Z v0=atoi(argv[1]),v1=atoi(argv[2]),b0=atoi(argv[3]),b1=atoi(argv[4]);
  maxdepth=atoi(argv[5]);central_box=argc==7;
  if(v0<0||v1<=v0||b1<=b0||v1>21504||b0< -22528||b1>22528||maxdepth<0||maxdepth>44)return 2;
  tree2(v0*(F/1024),v1*(F/1024),b0*(F/1024),b1*(F/1024),0);
  printf("v=[%lld,%lld]/1024 b=[%lld,%lld]/1024 leaves=%d tested=%d unresolved=%d\n",v0,v1,b0,b1,passes,calls,fails);
  return fails?1:0;
}
