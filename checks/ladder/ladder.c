// Least first-denominator rung m(n) for primes n in the six Mordell classes mod 840.
// For each prime n with n mod 840 in {1,121,169,289,361,529}, test m=3,7,11,... :
// x=(n+m)/4 is good iff -1 or -n lies in R(x)={prod q^e mod m, |e|<=v_q(x)}.
// Each solution found is checked: y,z integral (exact 128-bit) and 4xyz=n(xy+xz+yz) mod two primes.
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
typedef unsigned __int128 u128; typedef uint64_t u64;
static u64 mulmod(u64 a,u64 b,u64 m){return (u128)a*b%m;}
static u64 powmod(u64 a,u64 e,u64 m){u64 r=1;a%=m;while(e){if(e&1)r=mulmod(r,a,m);a=mulmod(a,a,m);e>>=1;}return r;}
static int isprime64(u64 n){ if(n<2)return 0; static const u64 sp[]={2,3,5,7,11,13,17,19,23,29,31,37};
 for(int i=0;i<12;i++){if(n%sp[i]==0)return n==sp[i];}
 u64 d=n-1;int s=0;while(!(d&1)){d>>=1;s++;}
 for(int i=0;i<7;i++){u64 a=sp[i];u64 x=powmod(a,d,n);if(x==1||x==n-1)continue;int ok=0;for(int r=1;r<s;r++){x=mulmod(x,x,n);if(x==n-1){ok=1;break;}}if(!ok)return 0;}return 1;}
static u64 gcdu(u64 a,u64 b){while(b){u64 t=a%b;a=b;b=t;}return a;}
static u64 rho(u64 n){ if(n%2==0)return 2; for(u64 c=1;;c++){u64 x=2,y=2,d=1,q=1,ys=2;u64 r=1;
  // Brent
  do{ x=y; for(u64 i=0;i<r;i++) y=(mulmod(y,y,n)+c)%n; u64 k=0;
      do{ ys=y; for(u64 i=0;i<128 && i<r-k;i++){ y=(mulmod(y,y,n)+c)%n; q=mulmod(q, x>y?x-y:y-x, n);} d=gcdu(q,n); k+=128;}while(k<r && d==1);
      r*=2; }while(d==1);
  if(d==n){ do{ ys=(mulmod(ys,ys,n)+c)%n; d=gcdu(x>ys?x-ys:ys-x,n);}while(d==1); }
  if(d!=n) return d; } }
static int *smallp; static int nsmall;
static int factor(u64 x,u64 *pf,int *ex){ // returns number of distinct primes
 int k=0; for(int i=0;i<nsmall;i++){u64 p=smallp[i]; if(p>1000||p*p>x)break; if(x%p==0){int e=0;while(x%p==0){x/=p;e++;} pf[k]=p;ex[k]=e;k++;}}
 u64 stack[64];int sp=0; if(x>1)stack[sp++]=x;
 while(sp){u64 y=stack[--sp]; if(isprime64(y)){int j;for(j=0;j<k;j++)if(pf[j]==y){ex[j]++;break;} if(j==k){pf[k]=y;ex[k]=1;k++;} continue;}
  u64 d=rho(y); stack[sp++]=d; stack[sp++]=y/d;}
 return k;}
#define MAXM 4096
static int R[MAXM],Rn[MAXM]; static u64 RU[MAXM],RV[MAXM],NU[MAXM],NV[MAXM];
static u64 P1=2305843009213693951ULL, P2=4611686018427387847ULL; // 2^61-1 and a 62-bit prime
static long long verify_fail=0;
static int check(u64 n,u64 x,u64 m,u64 u,u64 v,int kind){
 // integrality: m | (u+v) [kind 1] or m | (u+n v) [kind 2], exact in 128-bit; then the identity mod two primes
 u128 W = kind==1 ? (u128)u+v : (u128)u+(u128)n*v;
 if(W%m) return 0; if(x%u||x%v) return 0; W/=m;
 u64 Ps[2]={P1,P2}; for(int t=0;t<2;t++){u64 P=Ps[t]; u64 Wp=(u64)(W%P), N=n%P, X=x%P, Y, Z;
  if(kind==1){ Y=mulmod(mulmod(N,(x/v)%P,P),Wp,P); Z=mulmod(mulmod(N,(x/u)%P,P),Wp,P); }
  else { Y=mulmod(mulmod(N,(x/u)%P,P),Wp,P); Z=mulmod((x/v)%P,Wp,P); }
  u64 lhs=mulmod(mulmod(4,X,P),mulmod(Y,Z,P),P); u64 s=(mulmod(X,Y,P)+mulmod(X,Z,P))%P; s=(s+mulmod(Y,Z,P))%P; u64 rhs=mulmod(N,s,P); if(lhs!=rhs)return 0;}
 return 1;}
static long long egcdinv(long long a,long long m){long long g=m,x=0,x1=1,a1=a%m; if(a1<0)a1+=m; long long b=a1; while(b){long long q=g/b,t=g-q*b;g=b;b=t;t=x-q*x1;x=x1;x1=t;} if(x<0)x+=m; return x;}
// returns 1 if good, fills kind
static int good(u64 n,u64 m,u64 x){
 u64 pf[64];int ex[64]; int k=factor(x,pf,ex);
 for(u64 i=0;i<m;i++)R[i]=0; R[1]=1;RU[1]=1;RV[1]=1;
 for(int j=0;j<k;j++){u64 q=pf[j]%m; u64 qi=egcdinv(q,m);
  for(int e=0;e<ex[j];e++){ memcpy(Rn,R,sizeof(int)*m); memcpy(NU,RU,8*m); memcpy(NV,RV,8*m);
    for(u64 r=0;r<m;r++) if(R[r]){ u64 a=r*q%m, b=r*qi%m;
      if(!Rn[a]){Rn[a]=1; if(RV[r]%pf[j]==0){NU[a]=RU[r];NV[a]=RV[r]/pf[j];} else {NU[a]=RU[r]*pf[j];NV[a]=RV[r];}}
      if(!Rn[b]){Rn[b]=1; if(RU[r]%pf[j]==0){NU[b]=RU[r]/pf[j];NV[b]=RV[r];} else {NU[b]=RU[r];NV[b]=RV[r]*pf[j];}} }
    memcpy(R,Rn,sizeof(int)*m); memcpy(RU,NU,8*m); memcpy(RV,NV,8*m);} }
 u64 t1=m-1, t2=(m-n%m)%m;
 if(R[t1]){ if(!check(n,x,m,RU[t1],RV[t1],1)) verify_fail++; return 1;}
 if(R[t2]){ if(!check(n,x,m,RU[t2],RV[t2],2)) verify_fail++; return 2;}
 return 0;}
int main(int argc,char**argv){
 u64 lo=strtoull(argv[1],0,10), hi=strtoull(argv[2],0,10);
 u64 sq=(u64)sqrtl((long double)hi)+2;
 // small primes up to max(sq, 2e5)
 u64 L=sq>200000?sq:200000; char*s=calloc(L+1,1); smallp=malloc(sizeof(int)*(L/2+10)); nsmall=0;
 for(u64 i=2;i<=L;i++){ if(!s[i]){smallp[nsmall++]=i; for(u64 j=i*i;j<=L;j+=i)s[j]=1;} } free(s);
 int cls[6]={1,121,169,289,361,529}; int iscls[840]={0}; for(int i=0;i<6;i++)iscls[cls[i]]=1;
 long long hist[MAXM]={0}; long long cnt=0; u64 maxm=0, maxn=0;
 const u64 SEG=1<<24; char*seg=malloc(SEG);
 u64 start=lo - lo%840;
 for(u64 a=start;a<hi;a+=SEG){ u64 b=a+SEG; memset(seg,0,SEG);
  for(int i=0;i<nsmall;i++){u64 p=smallp[i]; if(p*p>=b)break; u64 j=((a+p-1)/p)*p; if(j<p*p)j=p*p; for(;j<b;j+=p)seg[j-a]=1;}
  for(u64 off=(840-(a%840))%840; off<SEG; off+=840){ for(int c=0;c<6;c++){ u64 n=a+off+cls[c]; if(n-a>=SEG) continue; if(n<lo||n>=hi||n<2) continue; if(seg[n-a]) continue;
     // n prime (n> sqrt range guaranteed by sieve unless small)
     u64 m; int g=0; for(m=3;m<MAXM;m+=4){ g=good(n,m,(n+m)/4); if(g)break; }
     if(m>=MAXM){printf("NOGOOD %llu\n",(unsigned long long)n);fflush(stdout);continue;}
     hist[m]++; cnt++; if(m>maxm){maxm=m;maxn=n; printf("REC n=%llu m=%llu\n",(unsigned long long)n,(unsigned long long)m); fflush(stdout);} } }
 }
 printf("RANGE %llu %llu primes=%lld maxm=%llu at %llu verify_fail=%lld\n",(unsigned long long)lo,(unsigned long long)hi,cnt,(unsigned long long)maxm,(unsigned long long)maxn,verify_fail);
 for(int m=3;m<MAXM;m+=4) if(hist[m]) printf("H %d %lld\n",m,hist[m]);
 return 0;}
