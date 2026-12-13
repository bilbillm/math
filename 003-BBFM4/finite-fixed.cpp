// Exact integer verification; GMP, 64-bit limb configuration, C++17.
// Usage: ./finite 32768 768
#include <gmpxx.h>
#include <cassert>
#include <stdexcept>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
#include <chrono>
using namespace std;
using Z=mpz_class;
using U=unsigned __int128;
using clk=std::chrono::steady_clock;
static_assert(GMP_NUMB_BITS==64);
// Return the leading 62 bits with a bias of 61 bits on the scale.
// For z>0: t*2^(e-61)<=z<(t+1)*2^(e-61), 2^61<=t<2^62.
struct Approx{
 uint64_t t;int e;
 explicit Approx(Z const &x){
  const auto z=x.get_mpz_t();
  if (mpz_sgn(z)<=0)throw runtime_error("support gap");
  int m=mpz_size(z);
  uint64_t hi=mpz_getlimbn(z,m-1),lo=m>1?mpz_getlimbn(z,m-2):0;
  int h=63-__builtin_clzll(hi);
  t=uint64_t((((U)hi<<64)|lo)>>(h+3));
  e=64*(m-1)+h;
 }
};
static uint64_t checked=0,fallback=0;
bool verify(const vector<Z>& a,int l,int r,bool printbad=true) {
 if(l>r)return true;
 Approx left(a[l-1]),mid(a[l]);
 for(int k=l;k<=r;++k){
   Approx right(a[k+1]);int de=2*mid.e-left.e-right.e;
   // de>=2 guarantees (mid.t^2)*2^de >= (left.t+1)*(right.t+1).
   // Otherwise multiply only by 1 or 2 here; always use exact fallback if unsure.
   bool ok=de>=2||(de>=0&&((U)mid.t*mid.t<<de)>=(U)(left.t+1)*(right.t+1));
   ++checked;
   if(!ok){
     ++fallback;
     if(a[k]*a[k]<a[k-1]*a[k+1]){
       if(printbad)cerr<<"violation at "<<k<<": "<<a[k-1]<<" "<<a[k]<<" "<<a[k+1]<<"\n";
       return false;
     }
   }
   left=mid;mid=right;
 }
 return true;
}
int main(int argc,char**argv){
 auto start=clk::now();
 int K=argc>1?atoi(argv[1]):32768, N=argc>2?atoi(argv[2]):768;
 if(K<16||K>200000||N<8||N>5000||N>8*(K+1))return 1;
 const int M=8*(K+1);
 cout<<"Cutoff "<<K<<" small n < "<<N<<" first recursive n = "<<M<<"\n";
 {
  vector<Z> a(K+2);a[0]=1;
  for(int i=1;i<=K+1;++i)
    for(int w=0;w<4;++w)
       for(int j=K+1;j>=i;--j)a[j]+=a[j-i];
  if(!verify(a,1,K))return 2;
  cout<<"Q^4 OK at all k through "<<K<<"\n"<<flush;
 }
 // Exact tails for small n are also covered. Coefficients above degree/2
 // are reflected; drops to the cutoff happen only after the base block.
 long long degree=0;vector<Z> a(1,Z(1));
 for(int n=1;n<M;++n){
   int d=n/(n&-n);
   if(n>=N&&d>K+1)continue;
   int cap=n<N?max(K+1,N*(N+1)/2+1):K+1;
   if(n==1||n==N)a.resize(cap+1);
   for(int i=d;i<=n;i*=2){
     int hi=(int)min<long long>(cap,degree+i);
     for(int j=hi;j>=i;--j)a[j]+=a[j-i];
     degree+=i;
   }
   // For n>=N the degree estimate may omit skipped factors, but
   // the cap is then fixed; deg always exceeds K by the first skip.
   int kmax=n<N?(int)(degree/2):(int)min<long long>(K,degree-1);
   int kmin=n<=8?1:max(1,d-1);
   bool expected=n!=3&&n!=5&&n!=6&&n!=7;
   if(verify(a,kmin,kmax,expected)!=expected){cerr<<" n="<<n<<"\n";return 3;}
   if(n<8&& !expected)cout<<"expected exception n="<<n<<"\n";
   if(n==N||n%8192==0)cout<<"n="<<n<<" checks="<<checked<<" exact fallback="<<fallback<<" time="<<chrono::duration<double>(clk::now()-start).count()<<"s\n"<<flush;
 }
 cout<<"PASS. n=1.."<<M-1<<"; K="<<K<<", N="<<N<<"; "<<checked<<" checked, "<<fallback<<" exact fallback. "<<chrono::duration<double>(clk::now()-start).count()<<"s\n";
}
