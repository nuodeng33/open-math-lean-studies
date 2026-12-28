module

public import Ch2Signed3Signs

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

def fscalar (u l:ℝ) : ℝ := (-4)*u^6*l^0 + (-98)*u^5*l^1 + (486)*u^5*l^0 + (6)*u^4*l^3 + (-499)*u^4*l^2 + ((6743/2))*u^4*l^1 + ((-9715/4))*u^4*l^0 + (-245)*u^2*l^5 + ((11083/2))*u^2*l^4 + (-30840)*u^2*l^3 + ((-74439/4))*u^2*l^2 + ((4390389/16))*u^2*l^1 + ((-8032689/32))*u^2*l^0 + ((117649/8))*u^0*l^6 + ((-1750329/4))*u^0*l^5 + ((152950707/32))*u^0*l^4 + ((-184554369/8))*u^0*l^3 + ((6096178179/128))*u^0*l^2 + ((-2780558361/64))*u^0*l^1 + ((7449150177/512))*u^0*l^0
theorem fscalar_eq (u l:ℝ) : AResultant.Regular.bieval (fP ℝ) (u,l)=fscalar u l := by
  rw [AResultant.Regular.bieval,fP,AQuadricResultant.eval_ofFn_eval]
  simp [Fin.sum_univ_succ,fscalar,fc0,fc1,fc2,fc3,fc4,fc5,fc6,eval_add,eval_mul,eval_pow,eval_C,eval_X] ; ring
theorem fderiv_u (u l:ℝ) : deriv (fun x=>fscalar x l) u=(-24)*u^5*l^0 + (-490)*u^4*l^1 + (2430)*u^4*l^0 + (24)*u^3*l^3 + (-1996)*u^3*l^2 + (13486)*u^3*l^1 + (-9715)*u^3*l^0 + (-490)*u^1*l^5 + (11083)*u^1*l^4 + (-61680)*u^1*l^3 + ((-74439/2))*u^1*l^2 + ((4390389/8))*u^1*l^1 + ((-8032689/16))*u^1*l^0 := by
  unfold fscalar
  have H:=((((((((((((((((((((((hasDerivAt_const u (-4:ℝ)).mul ((hasDerivAt_id u).pow 6)).mul (hasDerivAt_const u (l^0)))).add ((((hasDerivAt_const u (-98:ℝ)).mul ((hasDerivAt_id u).pow 5)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u (486:ℝ)).mul ((hasDerivAt_id u).pow 5)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u (6:ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u (-499:ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((6743/2):ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((-9715/4):ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u (-245:ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^5))))).add ((((hasDerivAt_const u ((11083/2):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^4))))).add ((((hasDerivAt_const u (-30840:ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u ((-74439/4):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((4390389/16):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((-8032689/32):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u ((117649/8):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^6))))).add ((((hasDerivAt_const u ((-1750329/4):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^5))))).add ((((hasDerivAt_const u ((152950707/32):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^4))))).add ((((hasDerivAt_const u ((-184554369/8):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u ((6096178179/128):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((-2780558361/64):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((7449150177/512):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^0))))
  convert H.deriv using 1
  · congr 1
  · simp; ring
theorem fderiv_l (u l:ℝ) : deriv (fun x=>fscalar u x) l=(-98)*u^5*l^0 + (18)*u^4*l^2 + (-998)*u^4*l^1 + ((6743/2))*u^4*l^0 + (-1225)*u^2*l^4 + (22166)*u^2*l^3 + (-92520)*u^2*l^2 + ((-74439/2))*u^2*l^1 + ((4390389/16))*u^2*l^0 + ((352947/4))*u^0*l^5 + ((-8751645/4))*u^0*l^4 + ((152950707/8))*u^0*l^3 + ((-553663107/8))*u^0*l^2 + ((6096178179/64))*u^0*l^1 + ((-2780558361/64))*u^0*l^0 := by
  unfold fscalar
  have H:=((((((((((((((((((((((hasDerivAt_const l (-4:ℝ)).mul (hasDerivAt_const l (u^6))).mul ((hasDerivAt_id l).pow 0))).add ((((hasDerivAt_const l (-98:ℝ)).mul (hasDerivAt_const l (u^5))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l (486:ℝ)).mul (hasDerivAt_const l (u^5))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l (6:ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l (-499:ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((6743/2):ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((-9715/4):ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l (-245:ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 5)))).add ((((hasDerivAt_const l ((11083/2):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 4)))).add ((((hasDerivAt_const l (-30840:ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l ((-74439/4):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((4390389/16):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((-8032689/32):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l ((117649/8):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 6)))).add ((((hasDerivAt_const l ((-1750329/4):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 5)))).add ((((hasDerivAt_const l ((152950707/32):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 4)))).add ((((hasDerivAt_const l ((-184554369/8):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l ((6096178179/128):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((-2780558361/64):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((7449150177/512):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 0)))
  convert H.deriv using 1
  · congr 1
  · simp; ring
def gscalar (u l:ℝ) : ℝ := (-49)*u^5*l^0 + (18)*u^4*l^2 + (-998)*u^4*l^1 + ((6743/2))*u^4*l^0 + (316)*u^3*l^3 + (-7599)*u^3*l^2 + ((68251/2))*u^3*l^1 + ((-69243/4))*u^3*l^0 + (1225)*u^2*l^4 + (-22166)*u^2*l^3 + (92520)*u^2*l^2 + ((74439/2))*u^2*l^1 + ((-4390389/16))*u^2*l^0 + ((-117649/4))*u^0*l^5 + ((2917215/4))*u^0*l^4 + ((-50983569/8))*u^0*l^3 + ((184554369/8))*u^0*l^2 + ((-2032059393/64))*u^0*l^1 + ((926852787/64))*u^0*l^0
theorem gscalar_eq (u l:ℝ) : AResultant.Regular.bieval (gP ℝ) (u,l)=gscalar u l := by
  rw [AResultant.Regular.bieval,gP,AQuadricResultant.eval_ofFn_eval]
  simp [Fin.sum_univ_succ,gscalar,gc0,gc1,gc2,gc3,gc4,gc5,eval_add,eval_mul,eval_pow,eval_C,eval_X] ; ring
theorem gderiv_u (u l:ℝ) : deriv (fun x=>gscalar x l) u=(-245)*u^4*l^0 + (72)*u^3*l^2 + (-3992)*u^3*l^1 + (13486)*u^3*l^0 + (948)*u^2*l^3 + (-22797)*u^2*l^2 + ((204753/2))*u^2*l^1 + ((-207729/4))*u^2*l^0 + (2450)*u^1*l^4 + (-44332)*u^1*l^3 + (185040)*u^1*l^2 + (74439)*u^1*l^1 + ((-4390389/8))*u^1*l^0 := by
  unfold gscalar
  have H:=(((((((((((((((((((((hasDerivAt_const u (-49:ℝ)).mul ((hasDerivAt_id u).pow 5)).mul (hasDerivAt_const u (l^0)))).add ((((hasDerivAt_const u (18:ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u (-998:ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((6743/2):ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u (316:ℝ)).mul ((hasDerivAt_id u).pow 3)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u (-7599:ℝ)).mul ((hasDerivAt_id u).pow 3)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((68251/2):ℝ)).mul ((hasDerivAt_id u).pow 3)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((-69243/4):ℝ)).mul ((hasDerivAt_id u).pow 3)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u (1225:ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^4))))).add ((((hasDerivAt_const u (-22166:ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u (92520:ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((74439/2):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((-4390389/16):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u ((-117649/4):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^5))))).add ((((hasDerivAt_const u ((2917215/4):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^4))))).add ((((hasDerivAt_const u ((-50983569/8):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u ((184554369/8):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((-2032059393/64):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((926852787/64):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^0))))
  convert H.deriv using 1
  · congr 1
  · simp; ring
theorem gderiv_l (u l:ℝ) : deriv (fun x=>gscalar u x) l=(36)*u^4*l^1 + (-998)*u^4*l^0 + (948)*u^3*l^2 + (-15198)*u^3*l^1 + ((68251/2))*u^3*l^0 + (4900)*u^2*l^3 + (-66498)*u^2*l^2 + (185040)*u^2*l^1 + ((74439/2))*u^2*l^0 + ((-588245/4))*u^0*l^4 + (2917215)*u^0*l^3 + ((-152950707/8))*u^0*l^2 + ((184554369/4))*u^0*l^1 + ((-2032059393/64))*u^0*l^0 := by
  unfold gscalar
  have H:=(((((((((((((((((((((hasDerivAt_const l (-49:ℝ)).mul (hasDerivAt_const l (u^5))).mul ((hasDerivAt_id l).pow 0))).add ((((hasDerivAt_const l (18:ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l (-998:ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((6743/2):ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l (316:ℝ)).mul (hasDerivAt_const l (u^3))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l (-7599:ℝ)).mul (hasDerivAt_const l (u^3))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((68251/2):ℝ)).mul (hasDerivAt_const l (u^3))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((-69243/4):ℝ)).mul (hasDerivAt_const l (u^3))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l (1225:ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 4)))).add ((((hasDerivAt_const l (-22166:ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l (92520:ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((74439/2):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((-4390389/16):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l ((-117649/4):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 5)))).add ((((hasDerivAt_const l ((2917215/4):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 4)))).add ((((hasDerivAt_const l ((-50983569/8):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l ((184554369/8):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((-2032059393/64):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((926852787/64):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 0)))
  convert H.deriv using 1
  · congr 1
  · simp; ring
def jscalar (u l:ℝ) : ℝ := (-864)*u^10*l^1 + (-58)*u^10*l^0 + (-28926)*u^9*l^2 + (305526)*u^9*l^1 + ((-2193013/2))*u^9*l^0 + (-432)*u^8*l^4 + (-441312)*u^8*l^3 + (7120498)*u^8*l^2 + (-34951410)*u^8*l^1 + ((82339715/2))*u^8*l^0 + (5688)*u^7*l^5 + (-3361535)*u^7*l^4 + (61725737)*u^7*l^3 + (-359111153)*u^7*l^2 + ((2561840789/4))*u^7*l^1 + ((-840811205/16))*u^7*l^0 + (144060)*u^6*l^6 + (-13731420)*u^6*l^5 + (249334755)*u^6*l^4 + (-1655433878)*u^6*l^3 + ((16490540733/4))*u^6*l^2 + ((-8680600395/4))*u^6*l^1 + ((-15180812127/16))*u^6*l^0 + (696780)*u^5*l^7 + (-30985989)*u^5*l^6 + ((2273931687/4))*u^5*l^5 + ((-10898559665/2))*u^5*l^4 + ((237092971335/8))*u^5*l^3 + ((-1453571535681/16))*u^5*l^2 + ((9430067861307/64))*u^5*l^1 + ((-1450902030183/16))*u^5*l^0 + (600250)*u^4*l^8 + (-31605196)*u^4*l^7 + (1179430309)*u^4*l^6 + (-21634576037)*u^4*l^5 + ((394978035061/2))*u^4*l^4 + ((-3720152317725/4))*u^4*l^3 + ((35565190362603/16))*u^4*l^2 + ((-39164317936947/16))*u^4*l^1 + ((131363868344319/128))*u^4*l^0 + (-83648439)*u^3*l^8 + ((16342692219/4))*u^3*l^7 + ((-616286729457/8))*u^3*l^6 + ((11680548250563/16))*u^3*l^5 + ((-59823596503557/16))*u^3*l^4 + ((658611866691981/64))*u^3*l^3 + ((-1835035082812233/128))*u^3*l^2 + ((2405008329125157/256))*u^3*l^1 + ((-577602607772169/256))*u^3*l^0 + (-144120025)*u^2*l^9 + ((24851115919/4))*u^2*l^8 + (-109392501225)*u^2*l^7 + ((4025824962831/4))*u^2*l^6 + (-5111075520531)*u^2*l^5 + ((438405497679681/32))*u^2*l^4 + ((-124986342590307/8))*u^2*l^3 + ((-59609394498357/64))*u^2*l^2 + ((3819587742638829/256))*u^2*l^1 + ((-8092564550487081/1024))*u^2*l^0
theorem jscalar_eq (u l:ℝ) : AResultant.Regular.bieval (jP ℝ) (u,l)=jscalar u l := by
  rw [AResultant.Regular.bieval,jP,AQuadricResultant.eval_ofFn_eval]
  simp [Fin.sum_univ_succ,jscalar,jc0,jc1,jc2,jc3,jc4,jc5,jc6,jc7,jc8,jc9,jc10,eval_add,eval_mul,eval_pow,eval_C,eval_X] ; ring
theorem jscalar_det (u l:ℝ) : jscalar u l = u*(deriv (fun x=>fscalar x l) u * deriv (fun x=>gscalar u x) l - deriv (fun x=>fscalar u x) l * deriv (fun x=>gscalar x l) u) := by
  rw [fderiv_u,gderiv_l,fderiv_l,gderiv_u]
  unfold jscalar;ring
theorem Q_factor : ∃ a:K,a≠0 ∧ (pen K).Q=H K*C a := by
  have hd:H K ∣ (pen K).c^8*(pen K).Q := by rw [←(pen K).factorization (bounds K) (c_coprime K)];exact H_dvd_res K
  obtain ⟨q,hq⟩:=(H_coprime_c K).pow_right.dvd_of_dvd_mul_left hd
  have hn:(pen K).Q≠0:=by intro h;have zz:=(conditions K).1;rw [h,natDegree_zero] at zz;omega
  have hqn:q≠0:=by intro h;exact hn (by rw [hq,h,mul_zero])
  have hHn:H K≠0:=by intro h;have hd:=H_degree K;rw [h,natDegree_zero] at hd;omega
  have hdeg := natDegree_mul hHn hqn
  rw [←hq,(conditions K).1,H_degree K] at hdeg
  have hq0:q.natDegree=0:=by omega
  have hc:=eq_C_of_natDegree_eq_zero hq0
  refine ⟨q.coeff 0,?_,hq.trans (congrArg (fun z=>H K*z) hc)⟩
  intro h;exact hqn (by rw [hc,h,C_0])
theorem Q_root (l:ℝ) : (pen ℝ).Q.eval l=0 ↔ (H ℝ).eval l=0 := by
  obtain ⟨a,ha,he⟩:=Q_factor ℝ
  rw [he,eval_mul,eval_C,mul_eq_zero]
  simp [ha]
theorem fAtRoot (l:ℝ) (hl:(H ℝ).eval l=0) : AResultant.Regular.bieval (fP ℝ) ((U ℝ).eval l,l)=0 := by
  obtain ⟨q,hq⟩:=fmod ℝ
  have he:=congrArg (eval l) hq
  simpa only [eval_sub,eval_zero,sub_zero,eval_mul,hl,zero_mul,AResultant.Regular.nested_eval_substitute] using he
theorem gAtRoot (l:ℝ) (hl:(H ℝ).eval l=0) : AResultant.Regular.bieval (gP ℝ) ((U ℝ).eval l,l)=0 := by
  obtain ⟨q,hq⟩:=gmod ℝ
  have he:=congrArg (eval l) hq
  simpa only [eval_sub,eval_zero,sub_zero,eval_mul,hl,zero_mul,AResultant.Regular.nested_eval_substitute] using he
theorem jAtRoot (l:ℝ) (hl:(H ℝ).eval l=0) : jscalar ((U ℝ).eval l) l=(D ℝ).eval l := by
  obtain ⟨q,hq⟩:=jmod ℝ
  have he:=congrArg (eval l) hq
  rw [eval_sub,eval_mul,hl,zero_mul,AResultant.Regular.nested_eval_substitute,jscalar_eq] at he
  exact sub_eq_zero.mp he
theorem root_common (l:ℝ) (hl:(H ℝ).eval l=0) : (pen ℝ).c.eval l≠0 ∧ (pen ℝ).common l ((U ℝ).eval l) := by
  refine ⟨Pencil.coprime_eval_ne_zero (H_coprime_c ℝ) hl,?_⟩
  unfold Pencil.common
  rw [f_eq ℝ,g_eq ℝ]
  exact ⟨fAtRoot l hl,gAtRoot l hl⟩
theorem root_u_ne (l:ℝ) (hl:(H ℝ).eval l=0) : (U ℝ).eval l≠0 := by
  exact (pen ℝ).common_ne_zero (root_common l hl).1 (by norm_num [pen]) (root_common l hl).2
theorem common_recovery (l u:ℝ) (hc:(pen ℝ).c.eval l≠0) (h:(pen ℝ).common l u) : (H ℝ).eval l=0 ∧ u=(U ℝ).eval l := by
  have hq:=(pen ℝ).Q_of_common (bounds ℝ) (c_coprime ℝ) hc h
  have hl:=(Q_root l).mp hq
  exact ⟨hl,(pen ℝ).unique_common_root (bounds ℝ) (c_coprime ℝ) l u _ hc (fun hQ=>Pencil.coprime_eval_ne_zero (conditions ℝ).2.2 hQ) h.1 h.2 (root_common l hl).2.1 (root_common l hl).2.2⟩
theorem f_actual (u l:ℝ) (hu:u≠0) : fscalar u l=(inp ℝ).fx u l := by
  rw [←fscalar_eq,←f_eq ℝ,←pencil_eq ℝ]
  exact (inp ℝ).pencil_f_eval u l hu
theorem g_actual (u l:ℝ) (hu:u≠0) : gscalar u l=(inp ℝ).fy u l/2 := by
  rw [←gscalar_eq,←g_eq ℝ,←pencil_eq ℝ]
  exact (inp ℝ).pencil_g_eval u l hu
theorem root_hessian (l:ℝ) (hl:(H ℝ).eval l=0) : (D ℝ).eval l=((U ℝ).eval l)^8*(inp ℝ).hessian ((U ℝ).eval l) l := by
  let u:ℝ:=(U ℝ).eval l
  have hu:u≠0:=root_u_ne l hl
  have hcom:=(root_common l hl).2
  rw [←pencil_eq ℝ] at hcom
  obtain ⟨hfx,hfy⟩:=((inp ℝ).pencil_common_iff u l hu).mp hcom
  have h1:(fun s=>fscalar s l)=ᶠ[𝓝 u](fun s=>(inp ℝ).fx s l):=by filter_upwards [continuousAt_id.eventually_ne hu] with s hs;exact f_actual s l hs
  have h2:(fscalar u)=(inp ℝ).fx u:=funext fun s=>f_actual u s hu
  have h3:(fun s=>gscalar s l)=ᶠ[𝓝 u](fun s=>(inp ℝ).fy s l/2):=by filter_upwards [continuousAt_id.eventually_ne hu] with s hs;exact g_actual s l hs
  have h4:(gscalar u)=(fun s=>(inp ℝ).fy u s/2):=funext fun s=>g_actual u s hu
  rw [←jAtRoot l hl,jscalar_det,h1.deriv_eq,h2,h3.deriv_eq,h4,deriv_div_const,deriv_div_const]
  have hd:=(inp ℝ).determinant hu hfx hfy
  unfold AQuadric.Input.jacobian at hd
  linear_combination hd/2
end
end MultiplicationBudget.Ch2Signed3
