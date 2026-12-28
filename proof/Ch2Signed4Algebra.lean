module

public import Ch2Signed4Trace

@[expose] public section
open Polynomial Matrix Filter Topology MultiplicationBudget.AResultant MultiplicationBudget.AQuadric
namespace MultiplicationBudget.Ch2Signed4
noncomputable section
open scoped Classical
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
variable (K : Type*) [Field K] [CharZero K]

theorem f_eq : (pen K).f = fP K := by
  unfold Pencil.f fP
  apply congrArg (Polynomial.ofFn 7)
  funext i; fin_cases i <;> apply Polynomial.funext <;> intro x <;> simp [pen,Pencil.a,Pencil.h,pc,pa0,pa1,pa2,pb,pJ,fc0,fc1,fc2,fc3,fc4,fc5,fc6,derivative_add,derivative_sub,derivative_mul,derivative_C,derivative_X_pow,eval_add,eval_mul,eval_sub,eval_pow,eval_C,eval_X] <;> ring
theorem f_zero : (fP K).map (evalRingHom (0:K)) = Fzero K := by
  apply Polynomial.funext; intro x
  rw [fP, Polynomial.ofFn_eq_sum_monomial]
  simp [map_sum, Polynomial.map_monomial, Fin.sum_univ_succ, eval_monomial, eval_mul, eval_add, eval_pow, eval_C, eval_X, fc0, fc1, fc2, fc3, fc4, fc5, fc6, Fzero]; ring
theorem g_eq : (pen K).g = gP K := by
  unfold Pencil.g gP
  apply congrArg (Polynomial.ofFn 6)
  funext i; fin_cases i <;> apply Polynomial.funext <;> intro x <;> simp [pen,Pencil.a,Pencil.h,pc,pa0,pa1,pa2,pb,pJ,gc0,gc1,gc2,gc3,gc4,gc5,derivative_add,derivative_sub,derivative_mul,derivative_C,derivative_X_pow,eval_add,eval_mul,eval_sub,eval_pow,eval_C,eval_X] <;> ring
theorem g_zero : (gP K).map (evalRingHom (0:K)) = Gzero K := by
  apply Polynomial.funext; intro x
  rw [gP, Polynomial.ofFn_eq_sum_monomial]
  simp [map_sum, Polynomial.map_monomial, Fin.sum_univ_succ, eval_monomial, eval_mul, eval_add, eval_pow, eval_C, eval_X, gc0, gc1, gc2, gc3, gc4, gc5, Gzero]; ring
theorem bounds : (pen K).Bounds := by rw [←pencil_eq K]; exact (inp K).pencil_bounds (general K).t
theorem c_coprime : IsCoprime (pen K).c (pen K).c.derivative := by rw [←pencil_eq K]; exact (inp K).pencil_c_coprime (general K).smooth
theorem H_degree : (H K).natDegree = 22 := by unfold H; compute_degree!
theorem H_deriv : (H K).derivative = Hp K := by
  apply Polynomial.funext; intro x
  simp [H,Hp,derivative_add,derivative_mul,derivative_C,derivative_X_pow,eval_add,eval_mul,eval_pow,eval_C,eval_X] ; ring
theorem bez_Hc : Ah K*H K+Bh K*pc K = 1 := by
  apply Polynomial.funext; intro x
  simp [Ah,H,Bh,pc,eval_C,eval_X,eval_pow,eval_add,eval_mul,eval_sub]
  ring
theorem bez_Hp : Ad K*H K+Bd K*Hp K = 1 := by
  apply Polynomial.funext; intro x
  simp [Ad,H,Bd,Hp,eval_C,eval_X,eval_pow,eval_add,eval_mul,eval_sub]
  ring
theorem bez_f0g0 : A0 K*Fzero K+B0 K*Gzero K = 1 := by
  apply Polynomial.funext; intro x
  simp [A0,Fzero,B0,Gzero,eval_C,eval_X,eval_pow,eval_add,eval_mul,eval_sub]
  ring
theorem H_coprime_c : IsCoprime (H K) (pen K).c := ⟨Ah K,Bh K,bez_Hc K⟩
theorem H_sep : Separable (H K) := by
  change IsCoprime (H K) (H K).derivative
  rw [H_deriv K]; exact ⟨Ad K,Bd K,bez_Hp K⟩
theorem H_dvd_res : H K ∣ (pen K).res := by
  apply one_common_root (pen K).f (pen K).g (pen K).f_le (pen K).g_le (H K) (U K)
  · rw [f_eq K]; simpa using fmod K
  · rw [g_eq K]; simpa using gmod K
theorem res_ne : (pen K).res ≠ 0 := by
  intro hz
  have h0 : resultant (Fzero K) (Gzero K) 6 5=0 := by
    rw [←f_zero K,←g_zero K,←f_eq K,←g_eq K,resultant_map_map,←Pencil.res,hz,map_zero]
  have hf:(Fzero K).natDegree=6 := by unfold Fzero; compute_degree!
  have hg:(Gzero K).natDegree=5 := by unfold Gzero; compute_degree!
  rw [←hf,←hg] at h0
  exact resultant_ne_zero _ _ (show IsCoprime (Fzero K) (Gzero K) from ⟨A0 K,B0 K,bez_f0g0 K⟩) h0
theorem conditions : (pen K).Q.natDegree=22 ∧ IsCoprime (pen K).Q (pen K).c ∧ (pen K).Q.Separable :=
  SampleAlgebra.quotient_conditions _ (bounds K) (c_coprime K) _ (H_degree K) (H_dvd_res K) (res_ne K) (H_coprime_c K) (H_sep K)
theorem axis_u (l t:K) (hc:((39/2))*l^2 + ((-115/2))*l^1 + ((627/8))*l^0=0) (h1:(1)*t^2*l^0 + (6)*l^3 + (-51)*l^2 + ((437/2))*l^1 + ((-1019/4))*l^0=0) (h2:(-36)*t^2*l^2 + (204)*t^2*l^1 + (-437)*t^2*l^0 + (396)*t^1*l^3 + (-3084)*t^1*l^2 + (10652)*t^1*l^1 + ((-21925/2))*t^1*l^0 + (-780)*l^4 + (12070)*l^3 + (-53969)*l^2 + ((196841/2))*l^1 + (-62790)*l^0=0) : False := by
  have hlin : (396)*t^1*l^3 + (-3084)*t^1*l^2 + (10652)*t^1*l^1 + ((-21925/2))*t^1*l^0 + (216)*l^5 + (-3840)*l^4 + (32962)*l^3 + (-130001)*l^2 + (245874)*l^1 + ((-696463/4))*l^0=0 := by linear_combination h2-((-36)*l^2 + (204)*l^1 + (-437)*l^0)*h1
  have hC : (46656)*l^10 + (-717984)*l^9 + (6332400)*l^8 + (-42790728)*l^7 + (255854992)*l^6 + (-1109900140)*l^5 + (2985045427)*l^4 + ((-8517247037/2))*l^3 + ((9741105879/4))*l^2 + ((1064697277/8))*l^1 + ((-2389160753/8))*l^0=0 := by linear_combination ((156816)*l^6 + (-2442528)*l^5 + (17947440)*l^4 + (-74383836)*l^3 + (181081804)*l^2 + (-233545100)*l^1 + ((480705625/4))*l^0)*h1-((396)*t^1*l^3 + (-3084)*t^1*l^2 + (10652)*t^1*l^1 + ((-21925/2))*t^1*l^0 + (-216)*l^5 + (3840)*l^4 + (-32962)*l^3 + (130001)*l^2 + (-245874)*l^1 + ((696463/4))*l^0)*hlin
  have hbad : (1:K)=0 := by linear_combination (((413833338370318579052496/1345432423495168282474309509915209))*l^1 + ((-1084271278419373883414702/1345432423495168282474309509915209))*l^0)*hC+(((-990144012051568390988371968/1345432423495168282474309509915209))*l^9 + ((14911804907150971286420114688/1345432423495168282474309509915209))*l^8 + ((-126359812428468645471219324288/1345432423495168282474309509915209))*l^7 + ((827685504552010475884555147008/1345432423495168282474309509915209))*l^6 + ((-4860652103605385559192883110208/1345432423495168282474309509915209))*l^5 + ((20121669337596366647179543700416/1345432423495168282474309509915209))*l^4 + ((-46194592944935486329925468156800/1345432423495168282474309509915209))*l^3 + ((39268434878384474976273697685068/1345432423495168282474309509915209))*l^2 + ((12981254847399604046734379436186/1345432423495168282474309509915209))*l^1 + ((13035025524651742109580338816158/1345432423495168282474309509915209))*l^0)*hc
  exact one_ne_zero hbad
theorem axis_w (l t:K) (hc:((39/2))*l^2 + ((-115/2))*l^1 + ((627/8))*l^0=0) (h1:(-8)*t^2*l^0 + (78)*t^1*l^1 + (-115)*t^1*l^0 + (10)*l^3 + (-140)*l^2 + ((971/2))*l^1 + (-546)*l^0=0) (h2:(-78)*t^3*l^0 + (-60)*t^2*l^2 + (794)*t^2*l^1 + (-1316)*t^2*l^0 + (396)*t^1*l^3 + (-3084)*t^1*l^2 + (10652)*t^1*l^1 + ((-21925/2))*t^1*l^0 + (-468)*l^4 + (4668)*l^3 + (-22908)*l^2 + (44998)*l^1 + ((-117185/4))*l^0=0) : False := by
  have hlin : ((-573/2))*t^1*l^3 + ((-4239/8))*t^1*l^2 + (3538)*t^1*l^1 + ((-90863/32))*t^1*l^0 + (-75)*l^5 + ((4991/8))*l^4 + ((3153/16))*l^3 + ((-427899/32))*l^2 + ((1977135/64))*l^1 + ((-256073/16))*l^0=0 := by linear_combination h2-(((39/4))*t^1*l^0 + ((15/2))*l^2 + ((-67/16))*l^1 + ((779/32))*l^0)*h1
  have hC : (-45000)*l^10 + ((-213105/2))*l^9 + (1980412)*l^8 + ((-25863837/8))*l^7 + ((-116725569/2))*l^6 + ((2613031897/32))*l^5 + ((4054601517/8))*l^4 + ((-97024765671/128))*l^3 + ((-20004279889/16))*l^2 + ((339370461943/128))*l^1 + ((-156828932079/128))*l^0=0 := by linear_combination (((328329/4))*l^6 + ((2428947/8))*l^5 + ((-111776415/64))*l^4 + ((-67916157/32))*l^3 + ((1987401089/128))*l^2 + ((-160736647/8))*l^1 + ((8256084769/1024))*l^0)*h1-((2292)*t^1*l^3 + (4239)*t^1*l^2 + (-28304)*t^1*l^1 + ((90863/4))*t^1*l^0 + (-600)*l^5 + (-17356)*l^4 + ((-27225/4))*l^3 + ((1839399/8))*l^2 + ((-6099307/16))*l^1 + ((6352077/32))*l^0)*hlin
  have hbad : (1:K)=0 := by linear_combination (((47848303932808524644458544/414491508045192839225672887335222543))*l^1 + ((-452361708760920918490509608/1243474524135578517677018662005667629))*l^0)*hC+(((36806387640621942034198880000/138163836015064279741890962445074181))*l^9 + ((239078596994566745934375984080/414491508045192839225672887335222543))*l^8 + ((-16266645360909361670805000248872/1243474524135578517677018662005667629))*l^7 + ((6297348172935540229505196101864/414491508045192839225672887335222543))*l^6 + ((158570862492332133257868449085700/414491508045192839225672887335222543))*l^5 + ((-628192893364941915013979514929753/1243474524135578517677018662005667629))*l^4 + ((-3733970286060042209695649357537095/828983016090385678451345774670445086))*l^3 + ((123942813803369986598679186766757/46054612005021426580630320815024727))*l^2 + ((47997205745701832751342583350750167/2486949048271157035354037324011335258))*l^1 + ((17587985524511005639397919102391655/2486949048271157035354037324011335258))*l^0)*hc
  exact one_ne_zero hbad
theorem actual_du (u w l:K) : (inp K).du u w l = (-8)*u^2*w^0*l^0 + (-6)*u^1*w^1*l^0 + (78)*u^1*w^0*l^1 + (-115)*u^1*w^0*l^0 + (-2)*u^0*w^1*l^2 + (10)*u^0*w^1*l^1 + (-47)*u^0*w^1*l^0 + (10)*u^0*w^0*l^3 + (-140)*u^0*w^0*l^2 + ((971/2))*u^0*w^0*l^1 + (-546)*u^0*w^0*l^0 := by
  simp only [AQuadric.Input.du,val_q,val_axis,val_mixed,val_T,val_cULW,val_cULL,val_cUU,val_cUW,val_cUL,val_rU]; dsimp [inp]; ring
theorem actual_dw (u w l:K) : (inp K).dw u w l = (-3)*u^2*w^0*l^0 + (-2)*u^1*w^0*l^2 + (10)*u^1*w^0*l^1 + (-47)*u^1*w^0*l^0 + (1)*u^0*w^2*l^0 + (6)*u^0*w^0*l^3 + (-51)*u^0*w^0*l^2 + ((437/2))*u^0*w^0*l^1 + ((-1019/4))*u^0*w^0*l^0 := by
  simp only [AQuadric.Input.dw,val_p,val_mixed,val_cULW,val_cWLL,val_cUW,val_cWL,val_rW]; dsimp [inp]; ring
theorem actual_dl (u w l:K) : (inp K).dl u w l = (39)*u^2*w^0*l^0 + (-4)*u^1*w^1*l^1 + (10)*u^1*w^1*l^0 + (30)*u^1*w^0*l^2 + (-280)*u^1*w^0*l^1 + ((971/2))*u^1*w^0*l^0 + (18)*u^0*w^1*l^2 + (-102)*u^0*w^1*l^1 + ((437/2))*u^0*w^1*l^0 + (-120)*u^0*w^0*l^3 + (1037)*u^0*w^0*l^2 + (-2918)*u^0*w^0*l^1 + ((11115/4))*u^0*w^0*l^0 := by
  simp only [AQuadric.Input.dl,val_p,val_q,val_T,val_cULW,val_cULL,val_cWLL,val_cLLL,val_cUL,val_cWL,val_cLL,val_rL]; dsimp [inp]; ring
theorem actual_conic (l:K) : (inp K).conic l = (39)*l^2 + (-115)*l^1 + ((627/4))*l^0 := by
  rw [AQuadric.Input.conic,val_T,val_middle,val_offset]; ring
theorem actual_normal (l:K) : (inp K).normal l = (-78)*l^1 + (115)*l^0 := by
  rw [AQuadric.Input.normal,val_middle,val_T]; ring
theorem open_all (x:Point K) (hs:(inp K).system x) : (inp K).conic x.l≠0 := by
  intro hc
  obtain ⟨h0,hu,hw,hl⟩ := ((inp K).high_iff x (general K).k).mp (((inp K).high_system x (general K).k).mpr hs)
  have huw:x.u*x.w=0 := by
    simp only [AQuadric.Input.E0,AQuadric.Input.constraint,hc,sub_zero,mul_assoc] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hc0 : ((39/2))*x.l^2 + ((-115/2))*x.l^1 + ((627/8))*x.l^0=0 := by rw [actual_conic K] at hc; linear_combination hc/2
  simp only [AQuadric.Input.Gu,AQuadric.Input.Gw,AQuadric.Input.Gl,actual_du K,actual_dw K,actual_dl K,actual_normal K] at hu hw hl
  rcases mul_eq_zero.mp huw with hU|hW
  · rw [hU] at hu hw hl
    apply axis_u K x.l x.w hc0
    · linear_combination hw
    · linear_combination ((-78)*x.l^1 + (115)*x.l^0)*hu-2*x.w*hl
  · rw [hW] at hu hw hl
    apply axis_w K x.l x.u hc0
    · linear_combination hu
    · linear_combination ((-78)*x.l^1 + (115)*x.l^0)*hw-2*x.u*hl
end
end MultiplicationBudget.Ch2Signed4
