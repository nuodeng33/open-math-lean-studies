module

public import Ch2Signed4Signs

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

def fscalar (u l:ℝ) : ℝ := (-8)*u^6*l^0 + (78)*u^5*l^1 + (-115)*u^5*l^0 + (10)*u^4*l^3 + ((-397/2))*u^4*l^2 + (658)*u^4*l^1 + ((-6249/8))*u^4*l^0 + (-117)*u^2*l^5 + ((2679/2))*u^2*l^4 + ((-15327/2))*u^2*l^3 + ((43057/2))*u^2*l^2 + ((-508369/16))*u^2*l^1 + ((638913/32))*u^2*l^0 + ((-59319/8))*u^0*l^6 + ((524745/8))*u^0*l^5 + ((-9050301/32))*u^0*l^4 + ((11478035/16))*u^0*l^3 + ((-145500993/128))*u^0*l^2 + ((135629505/128))*u^0*l^1 + ((-246491883/512))*u^0*l^0
theorem fscalar_eq (u l:ℝ) : AResultant.Regular.bieval (fP ℝ) (u,l)=fscalar u l := by
  rw [AResultant.Regular.bieval,fP,AQuadricResultant.eval_ofFn_eval]
  simp [Fin.sum_univ_succ,fscalar,fc0,fc1,fc2,fc3,fc4,fc5,fc6,eval_add,eval_mul,eval_pow,eval_C,eval_X] ; ring
theorem fderiv_u (u l:ℝ) : deriv (fun x=>fscalar x l) u=(-48)*u^5*l^0 + (390)*u^4*l^1 + (-575)*u^4*l^0 + (40)*u^3*l^3 + (-794)*u^3*l^2 + (2632)*u^3*l^1 + ((-6249/2))*u^3*l^0 + (-234)*u^1*l^5 + (2679)*u^1*l^4 + (-15327)*u^1*l^3 + (43057)*u^1*l^2 + ((-508369/8))*u^1*l^1 + ((638913/16))*u^1*l^0 := by
  unfold fscalar
  have H:=((((((((((((((((((((((hasDerivAt_const u (-8:ℝ)).mul ((hasDerivAt_id u).pow 6)).mul (hasDerivAt_const u (l^0)))).add ((((hasDerivAt_const u (78:ℝ)).mul ((hasDerivAt_id u).pow 5)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u (-115:ℝ)).mul ((hasDerivAt_id u).pow 5)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u (10:ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u ((-397/2):ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u (658:ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((-6249/8):ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u (-117:ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^5))))).add ((((hasDerivAt_const u ((2679/2):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^4))))).add ((((hasDerivAt_const u ((-15327/2):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u ((43057/2):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((-508369/16):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((638913/32):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u ((-59319/8):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^6))))).add ((((hasDerivAt_const u ((524745/8):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^5))))).add ((((hasDerivAt_const u ((-9050301/32):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^4))))).add ((((hasDerivAt_const u ((11478035/16):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u ((-145500993/128):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((135629505/128):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((-246491883/512):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^0))))
  convert H.deriv using 1
  · congr 1
  · simp; ring
theorem fderiv_l (u l:ℝ) : deriv (fun x=>fscalar u x) l=(78)*u^5*l^0 + (30)*u^4*l^2 + (-397)*u^4*l^1 + (658)*u^4*l^0 + (-585)*u^2*l^4 + (5358)*u^2*l^3 + ((-45981/2))*u^2*l^2 + (43057)*u^2*l^1 + ((-508369/16))*u^2*l^0 + ((-177957/4))*u^0*l^5 + ((2623725/8))*u^0*l^4 + ((-9050301/8))*u^0*l^3 + ((34434105/16))*u^0*l^2 + ((-145500993/64))*u^0*l^1 + ((135629505/128))*u^0*l^0 := by
  unfold fscalar
  have H:=((((((((((((((((((((((hasDerivAt_const l (-8:ℝ)).mul (hasDerivAt_const l (u^6))).mul ((hasDerivAt_id l).pow 0))).add ((((hasDerivAt_const l (78:ℝ)).mul (hasDerivAt_const l (u^5))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l (-115:ℝ)).mul (hasDerivAt_const l (u^5))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l (10:ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l ((-397/2):ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l (658:ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((-6249/8):ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l (-117:ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 5)))).add ((((hasDerivAt_const l ((2679/2):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 4)))).add ((((hasDerivAt_const l ((-15327/2):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l ((43057/2):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((-508369/16):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((638913/32):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l ((-59319/8):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 6)))).add ((((hasDerivAt_const l ((524745/8):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 5)))).add ((((hasDerivAt_const l ((-9050301/32):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 4)))).add ((((hasDerivAt_const l ((11478035/16):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l ((-145500993/128):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((135629505/128):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((-246491883/512):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 0)))
  convert H.deriv using 1
  · congr 1
  · simp; ring
def gscalar (u l:ℝ) : ℝ := (39)*u^5*l^0 + (30)*u^4*l^2 + (-397)*u^4*l^1 + (658)*u^4*l^0 + (-276)*u^3*l^3 + (1967)*u^3*l^2 + ((-12429/2))*u^3*l^1 + (6265)*u^3*l^0 + (585)*u^2*l^4 + (-5358)*u^2*l^3 + ((45981/2))*u^2*l^2 + (-43057)*u^2*l^1 + ((508369/16))*u^2*l^0 + ((59319/4))*u^0*l^5 + ((-874575/8))*u^0*l^4 + ((3016767/8))*u^0*l^3 + ((-11478035/16))*u^0*l^2 + ((48500331/64))*u^0*l^1 + ((-45209835/128))*u^0*l^0
theorem gscalar_eq (u l:ℝ) : AResultant.Regular.bieval (gP ℝ) (u,l)=gscalar u l := by
  rw [AResultant.Regular.bieval,gP,AQuadricResultant.eval_ofFn_eval]
  simp [Fin.sum_univ_succ,gscalar,gc0,gc1,gc2,gc3,gc4,gc5,eval_add,eval_mul,eval_pow,eval_C,eval_X] ; ring
theorem gderiv_u (u l:ℝ) : deriv (fun x=>gscalar x l) u=(195)*u^4*l^0 + (120)*u^3*l^2 + (-1588)*u^3*l^1 + (2632)*u^3*l^0 + (-828)*u^2*l^3 + (5901)*u^2*l^2 + ((-37287/2))*u^2*l^1 + (18795)*u^2*l^0 + (1170)*u^1*l^4 + (-10716)*u^1*l^3 + (45981)*u^1*l^2 + (-86114)*u^1*l^1 + ((508369/8))*u^1*l^0 := by
  unfold gscalar
  have H:=(((((((((((((((((((((hasDerivAt_const u (39:ℝ)).mul ((hasDerivAt_id u).pow 5)).mul (hasDerivAt_const u (l^0)))).add ((((hasDerivAt_const u (30:ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u (-397:ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u (658:ℝ)).mul ((hasDerivAt_id u).pow 4)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u (-276:ℝ)).mul ((hasDerivAt_id u).pow 3)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u (1967:ℝ)).mul ((hasDerivAt_id u).pow 3)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((-12429/2):ℝ)).mul ((hasDerivAt_id u).pow 3)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u (6265:ℝ)).mul ((hasDerivAt_id u).pow 3)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u (585:ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^4))))).add ((((hasDerivAt_const u (-5358:ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u ((45981/2):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u (-43057:ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((508369/16):ℝ)).mul ((hasDerivAt_id u).pow 2)).mul (hasDerivAt_const u (l^0))))).add ((((hasDerivAt_const u ((59319/4):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^5))))).add ((((hasDerivAt_const u ((-874575/8):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^4))))).add ((((hasDerivAt_const u ((3016767/8):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^3))))).add ((((hasDerivAt_const u ((-11478035/16):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^2))))).add ((((hasDerivAt_const u ((48500331/64):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^1))))).add ((((hasDerivAt_const u ((-45209835/128):ℝ)).mul ((hasDerivAt_id u).pow 0)).mul (hasDerivAt_const u (l^0))))
  convert H.deriv using 1
  · congr 1
  · simp; ring
theorem gderiv_l (u l:ℝ) : deriv (fun x=>gscalar u x) l=(60)*u^4*l^1 + (-397)*u^4*l^0 + (-828)*u^3*l^2 + (3934)*u^3*l^1 + ((-12429/2))*u^3*l^0 + (2340)*u^2*l^3 + (-16074)*u^2*l^2 + (45981)*u^2*l^1 + (-43057)*u^2*l^0 + ((296595/4))*u^0*l^4 + ((-874575/2))*u^0*l^3 + ((9050301/8))*u^0*l^2 + ((-11478035/8))*u^0*l^1 + ((48500331/64))*u^0*l^0 := by
  unfold gscalar
  have H:=(((((((((((((((((((((hasDerivAt_const l (39:ℝ)).mul (hasDerivAt_const l (u^5))).mul ((hasDerivAt_id l).pow 0))).add ((((hasDerivAt_const l (30:ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l (-397:ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l (658:ℝ)).mul (hasDerivAt_const l (u^4))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l (-276:ℝ)).mul (hasDerivAt_const l (u^3))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l (1967:ℝ)).mul (hasDerivAt_const l (u^3))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((-12429/2):ℝ)).mul (hasDerivAt_const l (u^3))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l (6265:ℝ)).mul (hasDerivAt_const l (u^3))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l (585:ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 4)))).add ((((hasDerivAt_const l (-5358:ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l ((45981/2):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l (-43057:ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((508369/16):ℝ)).mul (hasDerivAt_const l (u^2))).mul ((hasDerivAt_id l).pow 0)))).add ((((hasDerivAt_const l ((59319/4):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 5)))).add ((((hasDerivAt_const l ((-874575/8):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 4)))).add ((((hasDerivAt_const l ((3016767/8):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 3)))).add ((((hasDerivAt_const l ((-11478035/16):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 2)))).add ((((hasDerivAt_const l ((48500331/64):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 1)))).add ((((hasDerivAt_const l ((-45209835/128):ℝ)).mul (hasDerivAt_const l (u^0))).mul ((hasDerivAt_id l).pow 0)))
  convert H.deriv using 1
  · congr 1
  · simp; ring
def jscalar (u l:ℝ) : ℝ := (-2880)*u^10*l^1 + (3846)*u^10*l^0 + (47934)*u^9*l^2 + (-176883)*u^9*l^1 + (192965)*u^9*l^0 + (-1200)*u^8*l^4 + (-338896)*u^8*l^3 + (2006416)*u^8*l^2 + (-4581166)*u^8*l^1 + (3682634)*u^8*l^0 + (-8280)*u^7*l^5 + (1244461)*u^7*l^4 + (-9927968)*u^7*l^3 + (34099279)*u^7*l^2 + (-53829837)*u^7*l^1 + ((528752315/16))*u^7*l^0 + (114660)*u^6*l^6 + (-3033252)*u^6*l^5 + (21622095)*u^6*l^4 + (-86080258)*u^6*l^3 + ((786293601/4))*u^6*l^2 + ((-969570147/4))*u^6*l^1 + ((1985866715/16))*u^6*l^0 + (-290628)*u^5*l^7 + (4749741)*u^5*l^6 + ((2869647/4))*u^5*l^5 + ((-860177025/8))*u^5*l^4 + ((3366249557/8))*u^5*l^3 + ((-1516019413/2))*u^5*l^2 + ((45711277931/64))*u^5*l^1 + ((-37548969993/128))*u^5*l^0 + (136890)*u^4*l^8 + (5797116)*u^4*l^7 + ((-329686587/2))*u^4*l^6 + ((2496338325/2))*u^4*l^5 + ((-38902567595/8))*u^4*l^4 + ((22590723403/2))*u^4*l^3 + ((-515278655253/32))*u^4*l^2 + ((423803478473/32))*u^4*l^1 + ((-310846900873/64))*u^4*l^0 + (-36837099)*u^3*l^8 + ((2136346407/4))*u^3*l^7 + (-3701466639)*u^3*l^6 + ((246532732677/16))*u^3*l^5 + ((-669398755293/16))*u^3*l^4 + ((4843444179393/64))*u^3*l^3 + ((-2850789315699/32))*u^3*l^2 + ((15995982006675/256))*u^3*l^1 + ((-2549156546475/128))*u^3*l^0 + (34701615)*u^2*l^9 + (-559496808)*u^2*l^8 + (4311053955)*u^2*l^7 + ((-162326611863/8))*u^2*l^6 + ((255636136209/4))*u^2*l^5 + ((-4458896182485/32))*u^2*l^4 + ((1682927605957/8))*u^2*l^3 + ((-27171890000177/128))*u^2*l^2 + ((33348331605369/256))*u^2*l^1 + ((-18981171923571/512))*u^2*l^0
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
end MultiplicationBudget.Ch2Signed4
