module

public import Ch2Signed3Trace

@[expose] public section
open Polynomial Matrix Filter Topology MultiplicationBudget.AResultant MultiplicationBudget.AQuadric
namespace MultiplicationBudget.Ch2Signed3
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
theorem axis_u (l t:K) (hc:((-49/2))*l^2 + (243)*l^1 + ((-1953/8))*l^0=0) (h1:(1)*t^2*l^0 + (-10)*l^3 + (127)*l^2 + ((201/2))*l^1 + ((-4113/4))*l^0=0) (h2:(60)*t^2*l^2 + (-508)*t^2*l^1 + (-201)*t^2*l^0 + (-436)*t^1*l^3 + (11098)*t^1*l^2 + (-44914)*t^1*l^1 + ((26277/2))*t^1*l^0 + (588)*l^4 + (-42214)*l^3 + (430037)*l^2 + ((-2616955/2))*l^1 + ((1411587/2))*l^0=0) : False := by
  have hlin : (-436)*t^1*l^3 + (11098)*t^1*l^2 + (-44914)*t^1*l^1 + ((26277/2))*t^1*l^0 + (600)*l^5 + (-12112)*l^4 + (14262)*l^3 + (568313)*l^2 + (-1810628)*l^1 + ((1996461/4))*l^0=0 := by linear_combination h2-((60)*l^2 + (-508)*l^1 + (-201)*l^0)*h1
  have hC : (360000)*l^10 + (-16435360)*l^9 + (284731696)*l^8 + (-2496745472)*l^7 + (13795453276)*l^6 + (-64216399130)*l^5 + (296016341348)*l^4 + ((-1852969297135/2))*l^3 + ((5499510382903/4))*l^2 + ((-4612238329275/8))*l^1 + (71619330384)*l^0=0 := by linear_combination ((190096)*l^6 + (-9677456)*l^5 + (162330612)*l^4 + (-1008367916)*l^3 + (2308889542)*l^2 + (-1180205178)*l^1 + ((690480729/4))*l^0)*h1-((-436)*t^1*l^3 + (11098)*t^1*l^2 + (-44914)*t^1*l^1 + ((26277/2))*t^1*l^0 + (-600)*l^5 + (12112)*l^4 + (-14262)*l^3 + (-568313)*l^2 + (1810628)*l^1 + ((-1996461/4))*l^0)*hlin
  have hbad : (1:K)=0 := by linear_combination (((-1051364539423215018409900396688/1838253873303098759743853564692975148784387))*l^1 + ((64775693593750316728147837177232/12867777113121691318206974952850826041490709))*l^0)*hC+(((-12015594736265314496113147390720000/1429753012569076813134108328094536226832301))*l^9 + ((4816245995188611816895802127602836480/12867777113121691318206974952850826041490709))*l^8 + ((-80137222939463131537748345438416160768/12867777113121691318206974952850826041490709))*l^7 + ((219993325731208775256481322041922789120/4289259037707230439402324984283608680496903))*l^6 + ((-1133580113269407293526096516848903170432/4289259037707230439402324984283608680496903))*l^5 + ((5152604818372675449585279530700540675584/4289259037707230439402324984283608680496903))*l^4 + ((-10214313331609844797150960719954532741984/1838253873303098759743853564692975148784387))*l^3 + ((197754679009957488657800558797595406571600/12867777113121691318206974952850826041490709))*l^2 + ((-62895195541522212242214445477517212569424/4289259037707230439402324984283608680496903))*l^1 + ((-33706442653469063417712700828098758713256/12867777113121691318206974952850826041490709))*l^0)*hc
  exact one_ne_zero hbad
theorem axis_w (l t:K) (hc:((-49/2))*l^2 + (243)*l^1 + ((-1953/8))*l^0=0) (h1:(-4)*t^2*l^0 + (-98)*t^1*l^1 + (486)*t^1*l^0 + (6)*l^3 + (-401)*l^2 + ((4799/2))*l^1 + ((-5809/4))*l^0=0) (h2:(98)*t^3*l^0 + (-36)*t^2*l^2 + (1996)*t^2*l^1 + (-6743)*t^2*l^0 + (-436)*t^1*l^3 + (11098)*t^1*l^2 + (-44914)*t^1*l^1 + ((26277/2))*t^1*l^0 + (-980)*l^4 + (17306)*l^3 + (-51873)*l^2 + ((-299223/2))*l^1 + ((999459/2))*l^0=0) : False := by
  have hlin : (593)*t^1*l^3 + (6822)*t^1*l^2 + ((-647407/4))*t^1*l^1 + ((4839875/8))*t^1*l^0 + (-54)*l^5 + ((4043/2))*l^4 + ((176231/4))*l^3 + ((-6395545/8))*l^2 + ((49522933/16))*l^1 + ((-5500501/4))*l^0=0 := by linear_combination h2-(((-49/2))*t^1*l^0 + (9)*l^2 + ((405/4))*l^1 + (-1291)*l^0)*h1
  have hC : (-11664)*l^10 + (-154974)*l^9 + (7159321)*l^8 + (33795581)*l^7 + ((-2289062085/2))*l^6 + ((1205514739/2))*l^5 + ((-276591681953/4))*l^4 + ((43516019135433/16))*l^3 + ((-813478638025659/32))*l^2 + ((12407594495041887/128))*l^1 + ((-34503319786395689/256))*l^0=0 := by linear_combination ((351649)*l^6 + (8090892)*l^5 + ((-290832983/2))*l^4 + ((-5963175233/4))*l^3 + ((551206332649/16))*l^2 + ((-3133368954125/16))*l^1 + ((23424390015625/64))*l^0)*h1-((-2372)*t^1*l^3 + (-27288)*t^1*l^2 + (647407)*t^1*l^1 + ((-4839875/2))*t^1*l^0 + (-216)*l^5 + (-50028)*l^4 + (-204127)*l^3 + (15979191)*l^2 + (-125567686)*l^1 + ((1154087621/4))*l^0)*hlin
  have hbad : (1:K)=0 := by linear_combination (((7519098701275398416354026854912/144709853575897260021592944580804105212008275))*l^1 + ((-11225367046484436726923062264472/144709853575897260021592944580804105212008275))*l^0)*hC+(((-3579704785782703964422586499416064/144709853575897260021592944580804105212008275))*l^9 + ((-77722464646794130103996199139527936/144709853575897260021592944580804105212008275))*l^8 + ((1533004807650358969507424085166301088/144709853575897260021592944580804105212008275))*l^7 + ((4614207903006362229035712808223348752/28941970715179452004318588916160821042401655))*l^6 + ((-30638301004246833884646820242059502232/28941970715179452004318588916160821042401655))*l^5 + ((-1039909389363977154859838541305806372908/144709853575897260021592944580804105212008275))*l^4 + ((-30285563971585456689166991544690821211506/144709853575897260021592944580804105212008275))*l^3 + ((115271545370892212473272381165378032027263/28941970715179452004318588916160821042401655))*l^2 + ((-6059296518678186851126710302576729851189769/289419707151794520043185889161608210424016550))*l^1 + ((22418503994437461799592816154686401119629067/578839414303589040086371778323216420848033100))*l^0)*hc
  exact one_ne_zero hbad
theorem actual_du (u w l:K) : (inp K).du u w l = (-4)*u^2*w^0*l^0 + (8)*u^1*w^1*l^0 + (-98)*u^1*w^0*l^1 + (486)*u^1*w^0*l^0 + (-2)*u^0*w^1*l^2 + (44)*u^0*w^1*l^1 + (-45)*u^0*w^1*l^0 + (6)*u^0*w^0*l^3 + (-401)*u^0*w^0*l^2 + ((4799/2))*u^0*w^0*l^1 + ((-5809/4))*u^0*w^0*l^0 := by
  simp only [AQuadric.Input.du,val_q,val_axis,val_mixed,val_T,val_cULW,val_cULL,val_cUU,val_cUW,val_cUL,val_rU]; dsimp [inp]; ring
theorem actual_dw (u w l:K) : (inp K).dw u w l = (4)*u^2*w^0*l^0 + (-2)*u^1*w^0*l^2 + (44)*u^1*w^0*l^1 + (-45)*u^1*w^0*l^0 + (1)*u^0*w^2*l^0 + (-10)*u^0*w^0*l^3 + (127)*u^0*w^0*l^2 + ((201/2))*u^0*w^0*l^1 + ((-4113/4))*u^0*w^0*l^0 := by
  simp only [AQuadric.Input.dw,val_p,val_mixed,val_cULW,val_cWLL,val_cUW,val_cWL,val_rW]; dsimp [inp]; ring
theorem actual_dl (u w l:K) : (inp K).dl u w l = (-49)*u^2*w^0*l^0 + (-4)*u^1*w^1*l^1 + (44)*u^1*w^1*l^0 + (18)*u^1*w^0*l^2 + (-802)*u^1*w^0*l^1 + ((4799/2))*u^1*w^0*l^0 + (-30)*u^0*w^1*l^2 + (254)*u^0*w^1*l^1 + ((201/2))*u^0*w^1*l^0 + (120)*u^0*w^0*l^3 + (-2907)*u^0*w^0*l^2 + (9560)*u^0*w^0*l^1 + ((17463/4))*u^0*w^0*l^0 := by
  simp only [AQuadric.Input.dl,val_p,val_q,val_T,val_cULW,val_cULL,val_cWLL,val_cLLL,val_cUL,val_cWL,val_cLL,val_rL]; dsimp [inp]; ring
theorem actual_conic (l:K) : (inp K).conic l = (-49)*l^2 + (486)*l^1 + ((-1953/4))*l^0 := by
  rw [AQuadric.Input.conic,val_T,val_middle,val_offset]; ring
theorem actual_normal (l:K) : (inp K).normal l = (98)*l^1 + (-486)*l^0 := by
  rw [AQuadric.Input.normal,val_middle,val_T]; ring
theorem open_all (x:Point K) (hs:(inp K).system x) : (inp K).conic x.l≠0 := by
  intro hc
  obtain ⟨h0,hu,hw,hl⟩ := ((inp K).high_iff x (general K).k).mp (((inp K).high_system x (general K).k).mpr hs)
  have huw:x.u*x.w=0 := by
    simp only [AQuadric.Input.E0,AQuadric.Input.constraint,hc,sub_zero,mul_assoc] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by norm_num)
  have hc0 : ((-49/2))*x.l^2 + (243)*x.l^1 + ((-1953/8))*x.l^0=0 := by rw [actual_conic K] at hc; linear_combination hc/2
  simp only [AQuadric.Input.Gu,AQuadric.Input.Gw,AQuadric.Input.Gl,actual_du K,actual_dw K,actual_dl K,actual_normal K] at hu hw hl
  rcases mul_eq_zero.mp huw with hU|hW
  · rw [hU] at hu hw hl
    apply axis_u K x.l x.w hc0
    · linear_combination hw
    · linear_combination ((98)*x.l^1 + (-486)*x.l^0)*hu-2*x.w*hl
  · rw [hW] at hu hw hl
    apply axis_w K x.l x.u hc0
    · linear_combination hu
    · linear_combination ((98)*x.l^1 + (-486)*x.l^0)*hw-2*x.u*hl
end
end MultiplicationBudget.Ch2Signed3
