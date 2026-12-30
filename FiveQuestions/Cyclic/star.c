/* Seven readings per transition, using the existing validated integrator.
   The complex polydisk gives bounds for derivatives on its half-radius box. */
#define main cyclic_main
#include "cyclic.c"
#undef main
static double coords[3][6]={
 {-.27238616,-1.51306,-2.38047,-.14459794,-1.25414,.26741},
 {.26283462,.59257,.57750,.08296161,-.50876,.47017},
 {-.03973575,1.84436,2.14207,-.10447259,-.40589,.86523}};
static B aff(double *u,double lam){
 B t=cn(0),v=cn(0);t.a[1]=v.a[2]=lam;
 return plus(dec(u[0]),plus(mul(dec(u[1]),t),mul(dec(u[2]),v)));
}
static double jac(B r,double h,int i,double center){
 double u=2*r.r+ABS(r.a[1+i]-center*h);
 for(int j=3;j<LEN;j++)u+=ABS(r.a[j]);
 return u/h;
}
static int take(B K,B Q,B *res,double width){
 Path b;bad=0;
 init(&b,K,Q);
 for(int j=0;j<TICKS;j++){
    if(!step(&b)){
       printf("bad step %d %.4g\n",j,nv(b.r));
       return 0;
    }
 }
 B state[4];
 for(int i=0;i<4;i++)state[i]=widen(b.y[i],b.r[i]);
 B k=state[0],v=state[1],p=state[2],q=state[3];
 B u0=sc(sq(k),.5),a=sr(plus(sq(u0),sq(v)));
 B H=plus(mul(u0,q),mul(v,p));
 if(!(upper(H)<-12.301 && lower(a)>12 && upper(a)<16))return 0;
 B ia=iv(a),ir=iv(sr(a)),U=mul(k,ir),V=mul(v,ia);
 B t=sub(cn(1),mul(u0,ia));
 B Z=sub(mul(u0,p),mul(v,q)),z=mul(Z,ia);
 if(!(val(t)<1.05 && val(z)<.2499)) return 0;
 B start[]={mul(Z,ir),plus(b.s[0],sc(mul(coefc(),a),.5)),
   plus(b.s[1],mul(coefc(),mul(H,z)))};
 B h=mul(ia,ir);

 for(int i=0;i<3;i++){
    B g=cn(0);
    for(int j=3;j>=0;j--){
       B c=osc(4*i+j,t,z,V);
       g=plus(mul(h,g),j%2?c:mul(U,c));
    }
    B r=sub(start[i],mul(i?ir:ia,g));
    if(!i && !(val(r)<.171))return 0;
    res[i]=r;
    if(!(val(res[i])<40)) return 0;
 }
 B J0=sub(start[0],mul(ia,mul(U,sub(sc(mul(mul(u0,ia),sub(sq(mul(H,ia)),sc(sq(z),.5))),1./3),sc(mul(mul(V,mul(H,ia)),z),.5)))));
 if(!(lower(V)>.501))return 0;
 for(int i=0;i<2;i++){
   if(!(jac(a,width,i,0)<2.49 && jac(J0,width,i,0)<1.019 &&
        jac(U,width,i,0)<5.69 && jac(z,width,i,0)<.349))return 0;
 }
 return !bad;
}

int main(void){
 const double lam=0x1p-12;
 const double rd[3][4]={
     {-.3453,1.016,-2.906,.849},
     {.2304,1.928,-1.402,1.325},
     {-.2681,1.713,-1.221,2.030}};
 for(int j=0;j<3;j++){
   double *w=coords[j];
   B K=aff(w,lam),Q=aff(w+3,lam),m[3],p[3];
   if(!take(K,neg(Q),m,lam)||!take(K,Q,p,lam))return 1;
   B f[]={m[0],p[0],sub(p[1],m[1]),plus(p[2],m[2])};
   double e=0,ed=0,b=0;
   for(int i=0;i<2;i++){
      e=mx(e,ABS(f[i].a[0]-(i?(j==1?.17:-.17):0))+f[i].r);
      ed=mx(ed,jac(f[2],lam,i,rd[j][2+i]));
      for(int l=0;l<2;l++)b=mx(b,jac(f[i],lam,l,i==l?1:0));
   }
   double s=val(sub(f[2],dec(rd[j][0]))),t=val(sub(f[3],dec(rd[j][1])));
   printf("%d %.7g %.7g %.7g %.7g %.7g\n",j,e,b,ed,s,t);
   if(!(e<.0000012 && b<.0057 && ed<.0054 && s<.0012 && t<.0057))return 1;
 }
 return 0;
}
