#include <gmp.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char** argv){
 if(argc!=3)return 1;
 int e=atoi(argv[1]), span=atoi(argv[2]);
 if(e<7 || span<=0)return 1;
 mpz_t x,q,n; mpz_inits(x,q,n,NULL);
 mpz_set_ui(n,1);mpz_mul_2exp(n,n,e);mpz_sub_ui(n,n,5);
 mpz_set_ui(x,2);
 gmp_printf("0 %Zx\n",x);
 for(int j=1;j<=e;j++){
   mpz_mul(x,x,x);
   for(int i=0;i<2;i++){
     mpz_fdiv_q_2exp(q,x,e);mpz_fdiv_r_2exp(x,x,e);mpz_addmul_ui(x,q,5);
   }
   if(j%span==0||j==e){gmp_printf("%d %Zx\n",j,x);fflush(stdout);}
 }
 mpz_mod(x,x,n);
 fprintf(stderr,"%d %lu\n",e,mpz_get_ui(x));mpz_clears(x,q,n,NULL);
 return 0;
}
