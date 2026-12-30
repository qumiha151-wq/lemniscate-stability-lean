/* Checks the projections onto the two lines normal to the bounding rays.
 * The angular intervals also use the scale 2^58. */
#define SUB 32
typedef struct {I c,r;} Angle;

static void angle_box(Angle *out,Poly *p,I tail){
 I rad=tail+O/(4*SUB)+M+1;  /* |theta'|<1/2 in one step's time unit */
 for(int n=0;n<=M;n++)rad=add(rad,absnorm(p+n)-ab(p[n].x[0]));
 check(rad<O);
 for(int j=0;j<SUB;j++){
   I c=0;
   for(int n=M;n>=0;n--)c=add(p[n].x[0],(I)((Wide)c*(2*j+1)/(2*SUB)));
   check(ab(c)<3*O);
   out[j]=(Angle){c,rad};
 }
}

/* For |x|<3 the degree-12 Taylor error is at most 3^14/14! < 0.00006.
   There is ample room for the floors in one tenth of a thousandth. */
static I cosp(I x){
 check(ab(x)<3*O);
 I a=(I)((Wide)x*x/O),v=O,c=O;
 for(int j=1;j<=6;j++){
    v=(I)((Wide)v*a/O/(2*j)/(2*j-1));
    check(v<5*O);
    c=add(c,(j&1)?-v:v);
 }
 check(ab(c)<2*O);
 return c;
}
static void wedge(Angle *t,Poly *q,int id){
 const int n=40*SUB;
 I c=q->x[0],rad=absnorm(q)-ab(c);
 const I tol=O/10000;
 if(id>=0&&id<=726){
    Wide a=0,b=0;
    for(int j=0;j<n;j++){
       Angle x=t[j],y=t[n-1-j];
       check(add(x.c,x.r)<3*O);
       a+=cosp(x.c)-x.r-tol;
       b+=cosp(add(y.c,-c))-y.r-rad-tol;
       check(a>0&&b>0);
    }
 }else if(id>=932){
    Wide a=0;
    for(int j=0;j<32*SUB;j++)a+=cosp(t[j].c)+t[j].r+tol;
    check(a<0);
 }
}
