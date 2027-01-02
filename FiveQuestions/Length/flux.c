/* Strict tensor Bernstein verifier, binary64 round-to-nearest. */
#include <stdint.h>
#include <float.h>
#ifdef LEANCC
typedef void FILE;
extern FILE *fopen(const char*,const char*);
extern __SIZE_TYPE__ fread(void*,__SIZE_TYPE__,__SIZE_TYPE__,FILE*);
extern int fclose(FILE*);
extern int printf(const char*,...);
extern int atoi(const char*);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif
#if DBL_MANT_DIG != 53 || FLT_RADIX != 2 || defined(__FAST_MATH__)
#error Requires strict binary64 floating point
#endif
#define ABS __builtin_fabs
#define MAXD 76
#define V 144
#define ALL 20736
#define EDGE 1728
typedef double vec __attribute__((vector_size(32)));
typedef struct {double c[4],r[4];} box;
static double u[336][144][5][36], v[64][36][V];
static double p[8][12][3][16], q[64][16][V];
static double buf[MAXD+1][5][ALL];
static long long splits,good,local;
static int depth;
#define READ(a) if(fread(a,1,sizeof(a),f)!=sizeof(a))exit(2)
static void readtables(const char* path){
    FILE *f=fopen(path,"rb");
    if(!f)exit(2);
    READ(u); READ(v); READ(p); READ(q);
    unsigned char t;
    if(fread(&t,1,1,f)!=0 || fclose(f))exit(2);
}
static void dot(int b,int m,int h,double U[b][m][h],double W[h][V]){
    for(int i=0;i<b;i++) for(int j=0;j<m;j++){
        for(int s=0;s<V;s+=24){
            vec r[6]={0};
            for(int k=0;k<h;k++){
                double a=U[i][j][k];
                for(int l=0;l<6;l++){
                    vec w; __builtin_memcpy(&w,W[k]+s+4*l,sizeof(vec));
                    r[l]+=w*a;
                }
            }
            __builtin_memcpy(buf[0][j]+V*i+s,r,sizeof(r));
        }
    }
}
/* a-e, c-e and |b|+e are tested with slack. */
static int ok(double z[5][ALL],int edge){
    const double e=1.4e-10;
    if(edge){
        for(int j=0;j<3;j++)for(int i=0;i<EDGE;i++)if(!(z[j][i]>e))return 0;
    }else{
        for(int i=0;i<ALL;i++){
            double a=4*(z[0][i]-e);
            if(!(a>0))return 0;
            for(int j=1;j<5;j+=2){
                double b=ABS(z[j][i])+e;
                if(!(a*(z[j+1][i]-e)>b*b))return 0;
            }
        }
    }
    return 1;
}
static void bisect(double a[5][ALL],double b[5][ALL],int edge,int dir){
    int n=edge?EDGE:ALL;
    int s=(int[]){1728,144,12,1}[dir];
    for(int j=0;j<(edge?3:5);j++)
    for(int i=0;i<n;i+=12*s){
        double *p=a[j]+i,*q=b[j]+i;
        for(int r=0;r<12;r++){
            for(int l=0;l<s;l++) q[r*s+l]=p[l];
            for(int k=0;k<(11-r)*s;k++)p[k]=.5*(p[k]+p[k+s]);
        }
    }
}
static const double mid[4]={.5,.5,.39182655203060727,.25};
static const double unit[4]={1.57079632679489662,3.14159265358979324,1.57079632679489662,6.28318530717958648};
static void run(int d,int idx,box t,int edge){
    if(depth<d)depth=d;
    if(ok(buf[idx],edge)){good++;return;}
    int inside=!edge;
    int dir=edge;
    for(int i=edge;i<4;i++){
        if((ABS(t.c[i]-mid[i])+t.r[i])*unit[i]>.0017999)inside=0;
        if(t.r[i]*unit[i]>t.r[dir]*unit[dir])dir=i;
    }
    if(inside){local++;return;}
    if(d==MAXD){
        printf("Unresolved depth %d edge %d at ",d,edge);
        for(int i=0;i<4;i++)printf("%.14g ",t.c[i]*unit[i]-(i==3?unit[1]:0));
        printf("first corner ");
        for(int i=0;i<(edge?3:5);i++)printf("%.14g ",buf[idx][i][0]);
        printf("\n");exit(1);
    }
    splits++;
    bisect(buf[idx],buf[d+1],edge,dir);
    t.r[dir]*=.5;t.c[dir]-=t.r[dir];
    run(d+1,d+1,t,edge);
    t.c[dir]+=2*t.r[dir];
    run(d+1,idx,t,edge);
}
int main(int argc,char **argv){
    if(argc<3)return 2;
    readtables(argv[1]);
    int start=atoi(argv[2]),end=argc>3?atoi(argv[3]):start+1;
    if(start<0 || end<=start || end>344)return 2;
    for(int i=start;i<end;i++){
        int edge=i>=336;
        splits=good=local=depth=0;
        for(int j=0;j<64;j++){
            box t={{(i/16+.5)/16,(i%16+.5)/16,(j/16+.5)/4,(j%16+.5)/16},{1./32,1./32,.125,1./32}};
            if(edge){
                t.c[0]=1;t.r[0]=0;
                dot(12,3,16,p[i-336],q[j]);
            }else{
                if(i>=256){
                    t.r[0]=.02951672353008665;
                    t.c[0]=1.+(2*(i/16-16)+1)*t.r[0];
                }
                dot(144,5,36,u[i],v[j]);
            }
            run(0,0,t,edge);
        }
        if(good+local!=64+splits)return 2;
        printf("%d %lld %lld %lld %d\n",i,good,local,splits,depth);
    }
    return 0;
}
