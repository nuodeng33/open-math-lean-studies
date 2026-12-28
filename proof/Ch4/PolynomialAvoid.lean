module
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Order.Interval.Set.Infinite
public import Mathlib.Tactic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace MultiplicationBudget.DropUnion
open Set Metric
noncomputable section
theorem compact_nonzero_radius {A B:Type*} [MetricSpace A] [MetricSpace B]
    (K:Set A) (T:Set B) (f:A×B→ℝ) (hK:IsCompact K) (hne:K.Nonempty)
    (hf:Continuous f) (hw:∀ a∈K,∃ z∈T,f (a,z)≠0) :
    ∃ b:ℝ,0<b∧b≤1∧∀ a∈K,∃ z∈T,∀ w∈Metric.ball z b,f (a,w)≠0 := by
  classical
  have hw' (a:K):∃ z∈T,f (a.val,z)≠0:=hw a.val a.property
  choose z hz hnon using hw'
  have ho:IsOpen {u:A×B | f u≠0}:=hf.isOpen_preimage _ isOpen_ne
  have hloc (a:K):∃ r:ℝ,0<r∧Metric.ball (a.val,z a) r⊆{u:A×B|f u≠0}:=
    Metric.isOpen_iff.mp ho _ (hnon a)
  choose r hr hball using hloc
  have hc : K ⊆ ⋃ a:K,Metric.ball a.val (r a):=by
    intro a ha
    exact mem_iUnion.2 ⟨⟨a,ha⟩,Metric.mem_ball_self (hr ⟨a,ha⟩)⟩
  obtain ⟨t,ht⟩:=hK.elim_finite_subcover (fun a:K=>Metric.ball a.val (r a)) (fun _=>Metric.isOpen_ball) hc
  have htn:t.Nonempty:=by
    obtain ⟨a,ha⟩:=hne
    obtain ⟨i,hi⟩:=mem_iUnion.mp (ht ha)
    obtain ⟨hit,_⟩:=mem_iUnion.mp hi
    exact ⟨i,hit⟩
  let b:=min 1 (t.inf' htn r)
  have hb:0<b:=lt_min zero_lt_one ((Finset.lt_inf'_iff htn).mpr fun a _=>hr a)
  refine ⟨b,hb,min_le_left ..,?_⟩
  intro a ha
  obtain ⟨i,hi⟩:=mem_iUnion.mp (ht ha)
  obtain ⟨hit,hai⟩:=mem_iUnion.mp hi
  refine ⟨z i,hz i,fun w hw=>?_⟩
  have hbr:b≤r i:=(min_le_right ..).trans (Finset.inf'_le r hit)
  apply hball i
  change dist (a,w) (i.val,z i)<r i
  rw [Prod.dist_eq]
  exact max_lt_iff.mpr ⟨hai,lt_of_lt_of_le hw hbr⟩
end
end MultiplicationBudget.DropUnion

namespace MultiplicationBudget.DropUnion
open Set Metric
noncomputable section
open scoped BigOperators

abbrev AvoidExponent (n D:ℕ):=Fin n→Fin (D+1)
def avoidExponent (n D:ℕ) (i:AvoidExponent n D):Fin n→₀ℕ :=
  Finsupp.equivFunOnFinite.symm (fun j=>(i j).val)
theorem avoidExponent_apply (n D:ℕ) (i:AvoidExponent n D) (j:Fin n):
    avoidExponent n D i j=(i j).val := by simp [avoidExponent]
theorem avoidExponent_injective (n D:ℕ):Function.Injective (avoidExponent n D):=by
  intro a b h
  funext j
  apply Fin.ext
  simpa only [avoidExponent_apply] using congrArg (fun m:Fin n→₀ℕ=>m j) h

def avoidPoly (n D:ℕ) (c:AvoidExponent n D→ℝ):MvPolynomial (Fin n) ℝ:=
  ∑ i:AvoidExponent n D,MvPolynomial.monomial (avoidExponent n D i) (c i)
def avoidEval (n D:ℕ) (c:AvoidExponent n D→ℝ) (x:Fin n→ℝ):ℝ:=
  ∑ i:AvoidExponent n D,c i * ∏ j:Fin n,x j^(i j).val

theorem coeff_avoidPoly (n D:ℕ) (c:AvoidExponent n D→ℝ) (i:AvoidExponent n D):
    (avoidPoly n D c).coeff (avoidExponent n D i)=c i := by
  classical
  rw [avoidPoly,MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [MvPolynomial.coeff_monomial,ite_eq_right]
    exact fun h=>hj ((avoidExponent_injective n D h).symm)
  · intro h
    exact (h (Finset.mem_univ i)).elim

theorem avoidPoly_nonzero (n D:ℕ) (c:AvoidExponent n D→ℝ) (hc:c≠0):
    avoidPoly n D c≠0 := by
  intro hp
  apply hc
  funext i
  have hi:=coeff_avoidPoly n D c i
  rw [hp] at hi
  simpa using hi.symm

theorem avoidEval_eq_eval (n D:ℕ) (c:AvoidExponent n D→ℝ) (x:Fin n→ℝ):
    MvPolynomial.eval x (avoidPoly n D c)=avoidEval n D c x := by
  unfold avoidPoly avoidEval
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [MvPolynomial.eval_monomial,Finsupp.prod_fintype]
  · simp only [avoidExponent_apply]
  · intro j
    simp

theorem avoidEval_continuous (n D:ℕ):
    Continuous (fun z:(AvoidExponent n D→ℝ)×(Fin n→ℝ)=>avoidEval n D z.1 z.2) := by
  have h1 (i : AvoidExponent n D) :
      Continuous (fun z : (AvoidExponent n D→ℝ)×(Fin n→ℝ)=>z.1 i) :=
    (continuous_apply i).comp continuous_fst
  have h2 (j : Fin n) :
      Continuous (fun z : (AvoidExponent n D→ℝ)×(Fin n→ℝ)=>z.2 j) :=
    (continuous_apply j).comp continuous_snd
  unfold avoidEval
  exact continuous_finsetSum _ fun i _=>
    (h1 i).mul (continuous_finsetProd _ fun j _=>(h2 j).pow (i j).val)

def avoidHalfCube (n:ℕ):Set (Fin n→ℝ):=
  Set.pi Set.univ (fun _=>Ioo (-(1/(2*((n:ℝ)+1)))) (1/(2*((n:ℝ)+1))))

theorem avoidEval_exists (n D:ℕ) (c:AvoidExponent n D→ℝ) (hc:c≠0):
    ∃ x∈avoidHalfCube n,avoidEval n D c x≠0 := by
  by_contra! h
  apply avoidPoly_nonzero n D c hc
  apply MvPolynomial.funext_set (fun _ : Fin n=>Ioo (-(1/(2*((n:ℝ)+1)))) (1/(2*((n:ℝ)+1))))
  · intro i
    have hr:0<(1:ℝ)/(2*((n:ℝ)+1)):=by positivity
    exact Ioo_infinite (by linarith)
  · intro x hx
    rw [avoidEval_eq_eval,map_zero]
    exact h x hx

theorem avoidEval_smul (n D:ℕ) (a:ℝ) (c:AvoidExponent n D→ℝ) (x:Fin n→ℝ):
    avoidEval n D (a • c) x=a*avoidEval n D c x := by
  unfold avoidEval
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,mul_assoc]

theorem avoid_uniform_coefficients (n D:ℕ):
    ∃ b:ℝ,0<b∧b≤1∧∀ c:AvoidExponent n D→ℝ,c≠0→
      ∃ z∈avoidHalfCube n,∀ w∈Metric.ball z b,avoidEval n D c w≠0 := by
  let S : Set (AvoidExponent n D→ℝ):=Metric.sphere 0 1
  have hS:IsCompact S:=isCompact_sphere _ _
  have hne:S.Nonempty:=by
    refine ⟨fun _=>1,?_⟩
    change dist (fun _ : AvoidExponent n D=>(1:ℝ)) 0=1
    rw [dist_zero_right,pi_norm_const]
    norm_num
  have hw (c:AvoidExponent n D→ℝ) (hc:c∈S):
      ∃ z∈avoidHalfCube n,avoidEval n D c z≠0:=by
    apply avoidEval_exists
    intro he
    subst c
    simp [S] at hc
  obtain ⟨b,hb,hb1,hball⟩:=compact_nonzero_radius S (avoidHalfCube n)
    (fun z=>avoidEval n D z.1 z.2) hS hne (avoidEval_continuous n D) hw
  refine ⟨b,hb,hb1,?_⟩
  intro c hc
  have hn:0<‖c‖:=norm_pos_iff.mpr hc
  let a:=‖c‖⁻¹ • c
  have ha:a∈S:=by
    change dist a 0=1
    rw [dist_zero_right]
    unfold a
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  obtain ⟨z,hz,hw⟩:=hball a ha
  refine ⟨z,hz,fun w hm=>?_⟩
  intro hzero
  have hh:=hw w hm
  apply hh
  change avoidEval n D (‖c‖⁻¹ • c) w=0
  rw [avoidEval_smul,hzero,mul_zero]

theorem exp_le_totalDegree {n:ℕ} {p:MvPolynomial (Fin n) ℝ}
    {m:Fin n→₀ℕ} (hm:m∈p.support) (j:Fin n):m j≤p.totalDegree:=by
  have hs:=MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype] at hs
  · exact (Finset.single_le_sum (fun i _=>Nat.zero_le (m i)) (Finset.mem_univ j)).trans hs
  · intro i
    rfl

theorem avoidPoly_covers {n D:ℕ} (p:MvPolynomial (Fin n) ℝ) (hD:p.totalDegree≤D):
    ∃ c:AvoidExponent n D→ℝ,avoidPoly n D c=p:=by
  classical
  let c:AvoidExponent n D→ℝ:=fun i=>p.coeff (avoidExponent n D i)
  refine ⟨c,?_⟩
  ext m
  by_cases hm:∃ i:AvoidExponent n D,avoidExponent n D i=m
  · obtain ⟨i,rfl⟩:=hm
    exact coeff_avoidPoly n D c i
  · have hzero:p.coeff m=0:=by
      by_contra hn
      have hh:m∈p.support:=MvPolynomial.mem_support_iff.mpr hn
      let i:AvoidExponent n D:=fun j=>⟨m j,Nat.lt_succ_of_le ((exp_le_totalDegree hh j).trans hD)⟩
      apply hm
      refine ⟨i,Finsupp.ext fun j=>?_⟩
      rw [avoidExponent_apply]
    rw [hzero,avoidPoly,MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro i _
    rw [MvPolynomial.coeff_monomial,ite_eq_right]
    exact fun h=>hm ⟨i,h.symm⟩

theorem avoid_uniform_polynomial (n D:ℕ):
    ∃ b:ℝ,0<b∧b≤1∧∀ p:MvPolynomial (Fin n) ℝ,p≠0→p.totalDegree≤D→
      ∃ z∈avoidHalfCube n,∀ w∈Metric.ball z b,MvPolynomial.eval w p≠0 := by
  obtain ⟨b,hb,hb1,h⟩:=avoid_uniform_coefficients n D
  refine ⟨b,hb,hb1,?_⟩
  intro p hp hd
  obtain ⟨c,hc⟩:=avoidPoly_covers p hd
  have hn:c≠0:=by
    intro hz
    apply hp
    rw [←hc,hz]
    simp [avoidPoly]
  obtain ⟨z,hz,hw⟩:=h c hn
  exact ⟨z,hz,fun w hm=>by rw [←hc,avoidEval_eq_eval];exact hw w hm⟩
end
end MultiplicationBudget.DropUnion

namespace MultiplicationBudget.DropUnion
open Set Metric MvPolynomial
noncomputable section
open scoped BigOperators

def avoidAffine {n:ℕ} (a:Fin n→ℝ) (r:ℝ) (p:MvPolynomial (Fin n) ℝ) :=
  MvPolynomial.eval₂ MvPolynomial.C (fun i=>C (a i)+C r*X i) p

theorem avoidAffine_eval {n:ℕ} (a:Fin n→ℝ) (r:ℝ) (p:MvPolynomial (Fin n) ℝ)
    (z:Fin n→ℝ) :
    MvPolynomial.eval z (avoidAffine a r p)=MvPolynomial.eval (fun i=>a i+r*z i) p := by
  unfold avoidAffine
  rw [←MvPolynomial.eval_assoc]
  have he : (⇑(MvPolynomial.eval z) ∘ (fun i:Fin n=>C (a i)+C r*X i)) =
      (fun i:Fin n=>a i+r*z i) := by
    funext i
    simp
  rw [he]

theorem avoidAffine_nonzero {n:ℕ} (a:Fin n→ℝ) (r:ℝ) (hr:r≠0)
    (p:MvPolynomial (Fin n) ℝ) (hp:p≠0) : avoidAffine a r p≠0 := by
  intro h
  apply hp
  apply MvPolynomial.funext_set (fun _ : Fin n=>Set.univ)
  · intro i
    exact Set.infinite_univ
  · intro x _
    let z:Fin n→ℝ:=fun i=>(x i-a i)/r
    have he: (fun i=>a i+r*z i)=x:=by
      funext i
      dsimp [z]
      field_simp
      ring
    have hz:=avoidAffine_eval a r p z
    rw [h,map_zero,he] at hz
    simpa using hz.symm

theorem avoidAffine_degree {n:ℕ} (a:Fin n→ℝ) (r:ℝ) (p:MvPolynomial (Fin n) ℝ):
    (avoidAffine a r p).totalDegree≤p.totalDegree := by
  classical
  let g : Fin n→MvPolynomial (Fin n) ℝ := fun i=>C (a i)+C r*X i
  have hg (i:Fin n):(g i).totalDegree≤1:=by
    unfold g
    apply (MvPolynomial.totalDegree_add _ _).trans
    apply max_le
    · simp
    · apply (MvPolynomial.totalDegree_mul _ _).trans
      simp
  change (MvPolynomial.eval₂ C g p).totalDegree≤p.totalDegree
  have he:MvPolynomial.eval₂ C g p =
      ∑ m∈p.support,C (p.coeff m)*m.prod (fun i e=>g i^e):=by
    calc
      _ = MvPolynomial.eval₂ C g (∑ m∈p.support,monomial m (p.coeff m)) := by
        rw [←MvPolynomial.as_sum p]
      _ = _ := by simp only [MvPolynomial.eval₂_sum,MvPolynomial.eval₂_monomial]
  rw [he]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro m hm
  apply (MvPolynomial.totalDegree_mul _ _).trans
  simp only [MvPolynomial.totalDegree_C,zero_add]
  change (∏ i∈m.support,g i ^ m i).totalDegree≤p.totalDegree
  apply (MvPolynomial.totalDegree_finsetProd _ _).trans
  apply le_trans _ (MvPolynomial.le_totalDegree hm)
  change (∑ i∈m.support,(g i^m i).totalDegree)≤∑ i∈m.support,m i
  apply Finset.sum_le_sum
  intro i _
  apply (MvPolynomial.totalDegree_pow _ _).trans
  simpa using Nat.mul_le_mul_left (m i) (hg i)

end
end MultiplicationBudget.DropUnion

namespace MultiplicationBudget.DropUnion
open Set Metric MvPolynomial
noncomputable section
open scoped BigOperators

abbrev AvoidEucl (n:ℕ):=EuclideanSpace ℝ (Fin n)
def avoidEncode {n:ℕ} (z:Fin n → ℝ):AvoidEucl n:=WithLp.toLp 2 z
def avoidDecode {n:ℕ} (z:AvoidEucl n):Fin n → ℝ:=fun i=>z i

theorem avoid_half_norm {n:ℕ} {z:Fin n → ℝ} (hz:z ∈ avoidHalfCube n):
    ‖avoidEncode z‖ ≤ 1/2 := by
  have hN:0 < (n:ℝ)+1:=by positivity
  let r:ℝ:=1/(2*((n:ℝ)+1))
  have hr:0 < r:=by positivity
  have hcoord (i:Fin n): |z i| ≤ r:=by
    have hi:=hz i (Set.mem_univ i)
    change -r < z i  ∧  z i < r at hi
    exact abs_le.mpr ⟨hi.1.le,hi.2.le⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1/2)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  calc
    _  ≤  ∑ _i:Fin n, r^2 := Finset.sum_le_sum fun i _=>by
      change (z i)^2 ≤ r^2
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (z i)) hr.le).mpr (hcoord i)
    _ = (n:ℝ)*r^2 := by simp
    _  ≤  (1/2:ℝ)^2 := by
      dsimp [r]
      rw [div_pow,one_pow,←mul_div_assoc,mul_one]
      apply (div_le_iff₀ (by positivity : 0 < (2*((n:ℝ)+1))^2)).mpr
      nlinarith [sq_nonneg (n:ℝ)]

theorem avoid_decode_dist {n:ℕ} (x y:AvoidEucl n):
    dist (avoidDecode x) (avoidDecode y) ≤ dist x y := by
  rw [dist_eq_norm,dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  change ‖x i-y i‖ ≤ ‖x-y‖
  exact PiLp.norm_apply_le (x-y) i

-- The bound E on all unit points yields a linear bound on the actual cone.
theorem avoid_cone_bound {n:ℕ} (K:Set (AvoidEucl n))
    (h0:(0:AvoidEucl n) ∈ K) (hcone:∀ (r:ℝ) (x:AvoidEucl n),0  <  r  →  x  ∈  K  →  (r • x)  ∈  K)
    (hclosed:IsClosed K) (E:ℝ) (hE:∀ x:AvoidEucl n,‖x‖ = 1  →  infDist x K  ≤  E)
    (x:AvoidEucl n):infDist x K ≤ ‖x‖*E := by
  by_cases hx:x=0
  · subst x
    simp [Metric.infDist_zero_of_mem h0]
  have hn:0 < ‖x‖:=norm_pos_iff.mpr hx
  let u:AvoidEucl n:=‖x‖⁻¹ • x
  have hu:‖u‖=1:=by
    dsimp [u]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hn.le),inv_mul_cancel₀ hn.ne']
  obtain ⟨v,hv,he⟩:=hclosed.exists_infDist_eq_dist ⟨0,h0⟩ u
  have hxu:‖x‖ • u=x:=by
    dsimp [u]
    rw [smul_smul,mul_inv_cancel₀ hn.ne',one_smul]
  calc
    infDist x K  ≤  dist x (‖x‖ • v) := infDist_le_dist_of_mem (hcone _ _ hn hv)
    _ = ‖x‖*dist u v := by
      calc
        dist x (‖x‖ • v) = dist (‖x‖ • u) (‖x‖ • v) := congrArg (fun t => dist t (‖x‖ • v)) hxu.symm
        _ = ‖x‖ * dist u v := by
          rw [dist_eq_norm,dist_eq_norm,←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hn.le]
    _  ≤  ‖x‖*E := mul_le_mul_of_nonneg_left (he ▸ hE u hu) hn.le

-- This is the original dimension/degree-only constant, conditional solely on
-- the actual nonzero-exceptional-polynomial containment; the latter belongs
-- to the classification endpoint and must be discharged by its consumer.
theorem avoid_cone_comparison (n D:ℕ):
    ∃ C:ℝ, 0 < C  ∧  ∀ (K0 K:Set (AvoidEucl n))
      (P:MvPolynomial (Fin n) ℝ), P ≠ 0  →  P.totalDegree ≤ D  → 
      (0:AvoidEucl n) ∈ K0  →  K0⊆K  →  IsClosed K  → 
      (∀ (r:ℝ) (x:AvoidEucl n),0  <  r  →  x  ∈  K  →  (r • x)  ∈  K)  → 
      (∀ x ∈ K,x ∈ K0 ∨ MvPolynomial.eval (avoidDecode x) P=0)  → 
      ∀ E:ℝ,0  ≤  E  →  (∀ x:AvoidEucl n,‖x‖ = 1  →  infDist x K  ≤  E)  → 
      ∀ a:AvoidEucl n,‖a‖ = 1  →  infDist a K0  ≤  C*E := by
  obtain ⟨b,hb,hb1,hu⟩:=avoid_uniform_polynomial n D
  refine ⟨4/b,by positivity,?_⟩
  intro K0 K P hp hd h0 hk hc hcone hcover E hE hunit a ha
  let d:=infDist a K0
  have hd0:0 ≤ d:=infDist_nonneg
  have hd1:d ≤ 1:=by
    calc d ≤ dist a 0:=infDist_le_dist_of_mem h0
      _=1:=by rw [dist_zero_right,ha]
  by_cases hz:d=0
  · change d ≤ _
    rw [hz]
    positivity
  have hdp:0 < d:=lt_of_le_of_ne hd0 (Ne.symm hz)
  let r:=d/2
  have hr:0 < r:=by dsimp [r]; positivity
  let Q:=avoidAffine (avoidDecode a) r P
  obtain ⟨z,hz,hzavoid⟩:=hu Q (avoidAffine_nonzero _ _ hr.ne' P hp)
    ((avoidAffine_degree _ _ P).trans hd)
  let y:=a+r • avoidEncode z
  have hyclose:dist y a  ≤  r/2 := by
    dsimp [y]
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.le]
    calc
      r * ‖avoidEncode z‖  ≤  r * (1 / 2 : ℝ) := mul_le_mul_of_nonneg_left (avoid_half_norm hz) hr.le
      _ = r / 2 := by ring
  have hyn:‖y‖ ≤ 2 := by
    have hh:=norm_add_le a (r • avoidEncode z)
    rw [ha,norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.le] at hh
    have h:=mul_le_mul_of_nonneg_left (avoid_half_norm hz) hr.le
    dsimp [y,r] at *
    linarith
  have havoid:r*b ≤ infDist y K:=by
    apply (Metric.le_infDist ⟨0,hk h0⟩).mpr
    intro k hk'
    by_contra! hnear
    rcases hcover k hk' with hk0|hkP
    · have hdnear:d ≤ dist a k:=infDist_le_dist_of_mem hk0
      have ht:=dist_triangle a y k
      rw [dist_comm a y] at ht
      have hm:r*b ≤ r:=by simpa using mul_le_mul_of_nonneg_left hb1 hr.le
      dsimp [r] at *
      linarith
    · let w:Fin n → ℝ:=fun i=>(k i-a i)/r
      have he:(fun i=>avoidDecode a i+r*w i)=avoidDecode k:=by
        funext i
        dsimp [avoidDecode,w]
        field_simp
        ring
      have hw:‖(avoidEncode w)-avoidEncode z‖ < b:=by
        have hf:r • ((avoidEncode w)-avoidEncode z)=k-y:=by
          ext i
          change r*((k i-a i)/r-z i)=k i-(a i+r*z i)
          field_simp
          ring
        have heq:=congrArg norm hf
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr.le] at heq
        apply (lt_of_mul_lt_mul_left ?_ hr.le)
        rw [heq, ←dist_eq_norm, dist_comm]
        exact hnear
      have hwb: w ∈ Metric.ball z b:=by
        apply lt_of_le_of_lt (avoid_decode_dist (avoidEncode w) (avoidEncode z))
        rw [dist_eq_norm]
        exact hw
      have hh:=hzavoid w hwb
      apply hh
      rw [avoidAffine_eval,he]
      exact hkP
  have hupper:=avoid_cone_bound K (hk h0) hcone hc E hunit y
  have hbound:r*b ≤ 2*E:=havoid.trans (hupper.trans (mul_le_mul_of_nonneg_right hyn hE))
  change d ≤ 4/b*E
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hb).mpr
  dsimp [r] at hbound
  nlinarith

end
end MultiplicationBudget.DropUnion

#print axioms MultiplicationBudget.DropUnion.compact_nonzero_radius
#print axioms MultiplicationBudget.DropUnion.AvoidExponent
#print axioms MultiplicationBudget.DropUnion.avoidExponent
#print axioms MultiplicationBudget.DropUnion.avoidExponent_apply
#print axioms MultiplicationBudget.DropUnion.avoidExponent_injective
#print axioms MultiplicationBudget.DropUnion.avoidPoly
#print axioms MultiplicationBudget.DropUnion.avoidEval
#print axioms MultiplicationBudget.DropUnion.coeff_avoidPoly
#print axioms MultiplicationBudget.DropUnion.avoidPoly_nonzero
#print axioms MultiplicationBudget.DropUnion.avoidEval_eq_eval
#print axioms MultiplicationBudget.DropUnion.avoidEval_continuous
#print axioms MultiplicationBudget.DropUnion.avoidHalfCube
#print axioms MultiplicationBudget.DropUnion.avoidEval_exists
#print axioms MultiplicationBudget.DropUnion.avoidEval_smul
#print axioms MultiplicationBudget.DropUnion.avoid_uniform_coefficients
#print axioms MultiplicationBudget.DropUnion.exp_le_totalDegree
#print axioms MultiplicationBudget.DropUnion.avoidPoly_covers
#print axioms MultiplicationBudget.DropUnion.avoid_uniform_polynomial
#print axioms MultiplicationBudget.DropUnion.avoidAffine
#print axioms MultiplicationBudget.DropUnion.avoidAffine_eval
#print axioms MultiplicationBudget.DropUnion.avoidAffine_nonzero
#print axioms MultiplicationBudget.DropUnion.avoidAffine_degree
#print axioms MultiplicationBudget.DropUnion.AvoidEucl
#print axioms MultiplicationBudget.DropUnion.avoidEncode
#print axioms MultiplicationBudget.DropUnion.avoidDecode
#print axioms MultiplicationBudget.DropUnion.avoid_half_norm
#print axioms MultiplicationBudget.DropUnion.avoid_decode_dist
#print axioms MultiplicationBudget.DropUnion.avoid_cone_bound
#print axioms MultiplicationBudget.DropUnion.avoid_cone_comparison
