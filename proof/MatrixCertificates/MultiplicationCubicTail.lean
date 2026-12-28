module

public import MatrixCertificates.Degree32CubicResult
public import MatrixCertificates.MultiplicationRank32Membership
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

/-! A local-to-global transfer for the cubic coefficient. A neighborhood
hypothesis at one nonzero cubic monomial perturbation is sufficient on
the monic centered slice; the resulting targets have unrestricted nonzero
leading coefficient and unrestricted degree-31 coefficient. -/
namespace MultiplicationBudget.CubicTail
open Polynomial Filter Topology
noncomputable section

def anchor (κ : ℝ) : ℝ[X] := X^32+C κ*X^3

def lowerCoeffs (p : ℝ[X]) : Fin 31→ℝ := fun i=>p.coeff i

def AtMostSix (p : ℝ[X]) : Prop := ∃ n ≤ 6, Computes (inputs ℝ) n p

/-- A relative coefficient neighborhood on the monic centered slice. Only
its 31 freely variable coordinates belong to the neighborhood. -/
def LocalCover (κ : ℝ) (S : Set ℝ[X]) : Prop :=
  ∃ U ∈ 𝓝 (lowerCoeffs (anchor κ)), ∀ q : ℝ[X],
    q.natDegree≤32 → q.coeff 32=1 → q.coeff 31=0 → lowerCoeffs q ∈ U → q∈S

theorem affine_input {p : ℝ[X]} {n : ℕ} (h : Computes (inputs ℝ) n p) (a b : ℝ) :
    Computes (inputs ℝ) n (p.comp (C a*X+C b)) := by
  rw [comp_eq_aeval]
  apply h.linearImage
  change inputs ℝ ≤ Submodule.comap (aeval (C a*X+C b)).toLinearMap (inputs ℝ)
  apply Submodule.span_le.mpr
  intro q hq
  rcases hq with h | h
  · subst q
    change aeval (C a*X+C b) 1 ∈ inputs ℝ
    rw [map_one]; exact Submodule.subset_span (by simp)
  · obtain rfl : q=X := h
    change aeval (C a*X+C b) X ∈ inputs ℝ
    rw [aeval_X]
    have hx : (X:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
    have h1 : (1:ℝ[X]) ∈ inputs ℝ := Submodule.subset_span (by simp)
    exact (inputs ℝ).add_mem (by simpa only [← smul_eq_C_mul] using (inputs ℝ).smul_mem a hx)
      (by simpa [smul_eq_C_mul] using (inputs ℝ).smul_mem b h1)

private def shift (p : ℝ[X]) : ℝ := -p.coeff 31 / (32*p.coeff 32)

/-- Coefficients extend polynomially in the contraction parameter t,
including t=0. The shift removes the degree-31 coefficient for every t. -/
private def path (p : ℝ[X]) (κ t : ℝ) : ℝ[X] :=
  (∑ i ∈ Finset.range 33, C (p.coeff i / p.coeff 32 * t^(32-i))*(X+C (shift p*t))^i) +
    C κ*(X+C (shift p*t))^3

private theorem path_coeff (p : ℝ[X]) (κ t : ℝ) (j : ℕ) :
    (path p κ t).coeff j =
      (∑ i ∈ Finset.range 33, (p.coeff i / p.coeff 32 * t^(32-i)) *
        ((shift p*t)^(i-j)*(i.choose j : ℝ))) +
      κ*((shift p*t)^(3-j)*((3:ℕ).choose j : ℝ)) := by
  simp only [path,coeff_add,AddMonoidAlgebra.coeff_sum,sum_apply,coeff_C_mul,coeff_X_add_C_pow]

private theorem path_normal (p : ℝ[X]) (lc : p.coeff 32≠0) (κ t : ℝ) :
    (path p κ t).natDegree≤32 ∧ (path p κ t).coeff 32=1 ∧ (path p κ t).coeff 31=0 := by
  have low (j : ℕ) (hj : 31≤j) : ∑ i ∈ Finset.range 31,
      (p.coeff i / p.coeff 32*t^(32-i))*((shift p*t)^(i-j)*(i.choose j : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    simp [Nat.choose_eq_zero_of_lt ((Finset.mem_range.mp hi).trans_le hj)]
  refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun j hi => ?_),?_,?_⟩
  · rw [path_coeff,Finset.sum_eq_zero (fun i h => by
      simp [Nat.choose_eq_zero_of_lt (show i<j by have := Finset.mem_range.mp h; omega)])]
    simp [Nat.choose_eq_zero_of_lt (show 3<j by omega)]
  · rw [path_coeff,Finset.sum_range_succ,Finset.sum_range_succ,low 32 (by decide)]
    norm_num [lc,Nat.choose_eq_zero_of_lt (by decide : 3 < 32)]
  · rw [path_coeff,Finset.sum_range_succ,Finset.sum_range_succ,low 31 (by decide)]
    norm_num [shift,lc,Nat.choose_eq_zero_of_lt (by decide : 3 < 31)]
    field_simp; ring

private theorem at_zero (p : ℝ[X]) (lc : p.coeff 32≠0) (κ : ℝ) : path p κ 0=anchor κ := by
  unfold path anchor
  rw [Finset.sum_range_succ,Finset.sum_eq_zero (fun i hi => by
    have nz : 32-i≠0 := by have h := Finset.mem_range.mp hi; omega
    simp [zero_pow nz])]
  simp [lc]

private theorem path_cont (p : ℝ[X]) (κ : ℝ) : Continuous fun t=>lowerCoeffs (path p κ t) := by
  apply continuous_pi
  intro i
  simp only [lowerCoeffs,path_coeff]
  fun_prop

private theorem undo (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0)
    (κ t : ℝ) (ht : t≠0) :
    (p.coeff 32/t^32) • (path p κ t).comp (C t*X+C (-(shift p*t))) =
      p+C (κ*p.coeff 32/t^29)*X^3 := by
  let L := p.coeff 32
  change (L/t^32) • _ = p+C (κ*L/t^29)*X^3
  have hL : L≠0 := lc
  have inner : C t*X+C (-(shift p*t))+C (shift p*t) = C t*X := by simp
  rw [smul_eq_C_mul]
  simp only [path,add_comp,sum_comp,mul_comp,pow_comp,C_comp,X_comp,inner]
  rw [mul_add,Finset.mul_sum]
  have term (i : ℕ) (hi : i∈Finset.range 33) :
      C (L/t^32)*(C (p.coeff i / p.coeff 32*t^(32-i))*(C t*X)^i) = C (p.coeff i)*X^i := by
    have ex : 32-i+i=32 := by have := Finset.mem_range.mp hi; omega
    have poweq : t^(32-i)*t^i=t^32 := by rw [← pow_add,ex]
    have id : (L/t^32)*(p.coeff i/L*t^(32-i))*t^i=p.coeff i := by
      field_simp; linear_combination p.coeff i*poweq
    rw [mul_pow,← map_pow]
    calc _ = C ((L/t^32)*(p.coeff i/L*t^(32-i))*t^i)*X^i := by simp only [map_mul]; ring
         _ = _ := by rw [id]
  rw [Finset.sum_congr rfl term,← p.as_sum_range_C_mul_X_pow' (by omega : p.natDegree<33)]
  congr 1
  have id : (L/t^32)*κ*t^3=κ*L/t^29 := by field_simp
  rw [mul_pow,← map_pow,←id]
  simp only [map_mul]; ring

private theorem small_odd_root (δ r : ℝ) (hd : 0<δ) (hr : |r|<δ^29) :
    ∃ t : ℝ, |t|<δ ∧ t^29=r := by
  have h := intermediate_value_Ioo (a:=-δ) (b:=δ) (f:=fun t : ℝ => t^29)
    (by linarith) (continuous_id.pow 29).continuousOn
  have inside : r ∈ Set.Ioo ((-δ)^29) (δ^29) := by
    have ⟨lo,hi⟩ := abs_lt.mp hr
    exact ⟨by simpa only [show (-δ)^29 = -(δ^29) by ring] using lo,hi⟩
  obtain ⟨t,ht,eq⟩ := h inside
  exact ⟨t,abs_lt.mpr ht,eq⟩

/-- From one local hypothesis at X^32 + κ X³, both unbounded directions
of each real cubic-coefficient line consist of actual six-product outputs.
No normalization assumption is made on the fixed leading coefficient. -/
theorem large_additive_cubic_of_local {κ : ℝ} (hk : κ≠0) (loc : LocalCover κ {q | AtMostSix q})
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → AtMostSix (p+C b*X^3) := by
  obtain ⟨U,near,cover⟩ := loc
  have h0 : lowerCoeffs (path p κ 0)=lowerCoeffs (anchor κ) := by rw [at_zero p lc κ]
  have small := (path_cont p κ).continuousAt (x:=0)
  have event : ∀ᶠ t : ℝ in 𝓝 0, lowerCoeffs (path p κ t)∈U :=
    small.preimage_mem_nhds (h0 ▸ near)
  obtain ⟨δ,hd,ball⟩ := Metric.mem_nhds_iff.mp event
  let A := κ*p.coeff 32
  have ha : A≠0 := mul_ne_zero hk lc
  let N := |A| / δ^29
  have hn : 0<N := div_pos (abs_pos.mpr ha) (pow_pos hd _)
  refine ⟨N,hn,?_⟩
  intro b hb
  have hba : 0 < |b| := hn.trans hb
  have bne := abs_pos.mp hba
  have ratio : |A/b| < δ^29 := by
    rw [abs_div,div_lt_iff₀ hba]
    have h := (div_lt_iff₀ (pow_pos hd 29)).mp hb
    simpa only [mul_comm] using h
  obtain ⟨t,ht,e⟩ := small_odd_root δ (A/b) hd ratio
  have nt : t≠0 := by intro z; subst t; exact (div_ne_zero ha bne) (by simpa using e.symm)
  have hval : A/t^29=b := by rw [e]; field_simp
  obtain ⟨bound,mon,center⟩ := path_normal p lc κ t
  obtain ⟨n,hn,prog⟩ := cover _ bound mon center (ball (by simpa [Metric.mem_ball,Real.dist_eq] using ht))
  have found := (affine_input prog t (-(shift p*t))).scaleOutput (p.coeff 32/t^32)
  rw [undo p hp lc κ t nt] at found
  change κ*p.coeff 32/t^29=b at hval
  rw [hval] at found
  exact ⟨n,hn,found⟩

/-- Replace exactly the cubic coefficient of the given polynomial. -/
def withCubic (p : ℝ[X]) (b : ℝ) : ℝ[X] := p+C (b-p.coeff 3)*X^3

theorem withCubic_coeff (p : ℝ[X]) (b : ℝ) (i : ℕ) :
    (withCubic p b).coeff i = if i=3 then b else p.coeff i := by
  simp only [withCubic,coeff_add,coeff_C_mul_X_pow]
  by_cases eq : i=3 <;> simp [eq]

theorem large_cubic_of_local {κ : ℝ} (hk : κ≠0) (loc : LocalCover κ {q | AtMostSix q})
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → AtMostSix (withCubic p b) := by
  obtain ⟨M,hm,allB⟩ := large_additive_cubic_of_local hk loc p hp lc
  refine ⟨M+|p.coeff 3|,by positivity,?_⟩
  intro b hb
  apply allB
  have tri : |b| ≤ |b-p.coeff 3|+|p.coeff 3| := by
    simpa only [sub_add_cancel] using abs_add_le (b-p.coeff 3) (p.coeff 3)
  linarith

/-- A neighborhood certificate for any of the three actual degree-32 wire
schedules supplies the local hypothesis. The threshold depends on the
other fixed coefficients; either sign of the leading coefficient is allowed. -/
theorem large_cubic_of_local_chart (s : Rank32.Shape) {κ : ℝ} (hk : κ≠0)
    (loc : LocalCover κ (Set.range (fun z : Fin 35→ℝ => Rank32.wire s (fun i=>C (z i)) X)))
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → AtMostSix (withCubic p b) := by
  apply large_cubic_of_local hk _ p hp lc
  obtain ⟨U,hu,cover⟩ := loc
  refine ⟨U,hu,?_⟩
  intro q bound mon center near
  obtain ⟨z,rfl⟩ := cover q bound mon center near
  exact ⟨6,le_rfl,Rank32.wire_computes s z⟩

/-- The full ambient coefficient-cube interface for a local certificate.
The bound excludes the cubic and leading coefficients from the constraints
on A. A may in particular be taken as the maximum of 1 and the 31
remaining lower coefficient ratios. -/
theorem large_cubic_bound_of_cube {κ ε : ℝ} (hk : κ≠0) (hε : 0<ε)
    (cube : ∀ q : ℝ[X], q.natDegree≤32 →
      (∀ i : Fin 33, |(anchor κ).coeff i-q.coeff i| ≤ ε) → Computes (inputs ℝ) 6 q)
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0)
    (A : ℝ) (hA : 1≤A)
    (major : ∀ i : Fin 32, i.val≠3 → |p.coeff i/p.coeff 32| ≤ ε*A)
    (b : ℝ) (hb : |κ*p.coeff 32| * A^29 < |b|) :
    Computes (inputs ℝ) 6 (withCubic p b) := by
  let L := p.coeff 32
  have nz : κ*L≠0 := mul_ne_zero hk lc
  have pa : 0<A := by linarith
  have p29 : 0<A^29 := pow_pos pa _
  have bpos : 0 < |b| := (mul_pos (abs_pos.mpr nz) p29).trans hb
  have bn := abs_pos.mp bpos
  have ratio : |(κ*L)/b| < (1/A)^29 := by
    rw [abs_div,div_pow,one_pow,div_lt_div_iff₀ bpos p29]
    simpa only [one_mul] using hb
  obtain ⟨t,ht,pt⟩ := small_odd_root (1/A) ((κ*L)/b) (one_div_pos.mpr pa) ratio
  have nt : t≠0 := by intro z; subst t; exact (div_ne_zero nz bn) (by simpa using pt.symm)
  have t1 : |t| ≤ 1 := ht.le.trans (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) hA |>.trans (by norm_num))
  let P := withCubic p b
  let q := (t^32/L) • P.comp (C t⁻¹*X)
  have coeff (i : ℕ) : q.coeff i=(t^32/L)*(P.coeff i*t⁻¹^i) := by simp [q]
  have norm (i : ℕ) (h : i≤32) : q.coeff i=P.coeff i/L*t^(32-i) := by
    rw [coeff,inv_pow]
    have poweq : t^(32-i)*t^i=t^32 := by rw [←pow_add,Nat.sub_add_cancel h]
    rw [←poweq]; field_simp
  have localProgram : Computes (inputs ℝ) 6 q := by
    apply cube
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [coeff,show P.coeff i=p.coeff i by simp only [P,withCubic_coeff,ite_eq_right (by omega : i≠3)],
        coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi),zero_mul,mul_zero]
    · intro i
      have le : i.val≤32 := by omega
      rw [norm i le]
      by_cases top : i.val=32
      · simp [anchor,top,P,withCubic_coeff,L,lc,coeff_X_pow,hε.le]
      by_cases cubic : i.val=3
      · have id : b/L*t^29=κ := by rw [pt]; field_simp [show L≠0 from lc,bn]
        simpa [anchor,cubic,P,withCubic_coeff,coeff_X_pow,coeff_C_mul_X_pow,id] using hε.le
      have positive : 1≤32-i.val := by omega
      have power : |t| ^ (32-i.val)≤|t| := by
        simpa only [pow_one] using (pow_le_pow_of_le_one (abs_nonneg t) t1 (m:=1) (n:=32-i.val) positive)
      have small : (ε*A)* |t| ≤ ε := by
        have h := (lt_div_iff₀ pa).mp ht
        calc ε*A* |t| = ε*(|t| * A) := by ring
             _ ≤ ε*1 := mul_le_mul_of_nonneg_left h.le hε.le
             _ = _ := mul_one _
      have zero : (anchor κ).coeff i=0 := by
        simp only [anchor,coeff_add,coeff_C_mul_X_pow,coeff_X_pow,ite_eq_right top,ite_eq_right cubic,add_zero]
      rw [zero,zero_sub,abs_neg,abs_mul,abs_pow]
      have hi : i.val < 32 := by omega
      change |(withCubic p b).coeff i/L| * |t| ^ (32-i.val)≤ε
      rw [withCubic_coeff,ite_eq_right cubic]
      exact ((mul_le_mul (major ⟨i.val,hi⟩ cubic) power (pow_nonneg (abs_nonneg _) _) (mul_nonneg hε.le pa.le))).trans small
  have result := (localProgram.rescaleInput t).scaleOutput (L/t^32)
  have recover : (L/t^32) • q.comp (C t*X)=P := by
    ext i
    simp only [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,comp_C_mul_X_coeff,coeff,inv_pow]
    field_simp [L,lc]
  rw [recover] at result; exact result

/-- A concrete threshold computed solely from the fixed coefficients.
The degree-three coordinate is omitted from the finite maximum. -/
def scaleFor (p : ℝ[X]) (ε : ℝ) : ℝ :=
  max 1 (Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 32 => if i.val=3 then 0 else |p.coeff i/p.coeff 32| / ε))

theorem large_cubic_explicit {κ ε : ℝ} (hk : κ≠0) (hε : 0<ε)
    (cube : ∀ q : ℝ[X], q.natDegree≤32 →
      (∀ i : Fin 33, |(anchor κ).coeff i-q.coeff i| ≤ ε) → Computes (inputs ℝ) 6 q)
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0)
    (b : ℝ) (hb : |κ*p.coeff 32| * (scaleFor p ε)^29 < |b|) :
    Computes (inputs ℝ) 6 (withCubic p b) := by
  apply large_cubic_bound_of_cube hk hε cube p hp lc (scaleFor p ε) (le_max_left ..) _ b hb
  intro i hi
  let f (j : Fin 32) := if j.val=3 then (0:ℝ) else |p.coeff j/p.coeff 32| / ε
  have upper : f i ≤ Finset.univ.sup' Finset.univ_nonempty f := Finset.le_sup' _ (Finset.mem_univ i)
  apply (div_le_iff₀' hε).mp
  exact (by simpa only [f,ite_eq_right hi] using! upper.trans (le_max_right 1 _))

#print axioms large_cubic_explicit
#print axioms large_cubic_bound_of_cube
#print axioms large_cubic_of_local
#print axioms large_cubic_of_local_chart
end
end MultiplicationBudget.CubicTail

namespace MultiplicationBudget
open Polynomial
noncomputable section

/-- Cubic coefficient of the certified local target. -/
def certifiedCubic : ℝ := -(788978928213 : ℝ)/70368744177664
/-- Uniform coefficient radius of the local cube. -/
def certifiedRadius : ℝ := (1:ℝ)/2^26

/-- A computable sufficient threshold from the certified full coefficient cube. -/
def cubicTailThreshold (p : ℝ[X]) : ℝ :=
  |certifiedCubic*p.coeff 32| * (CubicTail.scaleFor p certifiedRadius)^29

/-- Unconditional exact six-product coverage beyond the displayed threshold. -/
theorem six_products_large_cubic_explicit
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0)
    (b : ℝ) (hb : cubicTailThreshold p < |b|) : Computes (inputs ℝ) 6 (CubicTail.withCubic p b) := by
  apply CubicTail.large_cubic_explicit (κ:=certifiedCubic) (ε:=certifiedRadius)
    (by norm_num [certifiedCubic]) (by norm_num [certifiedRadius]) _ p hp lc b hb
  exact six_products_near_cubic

/-- On each degree-32 line obtained by varying only the cubic coefficient,
both sufficiently distant rays consist of actual outputs. -/
theorem six_products_large_cubic
    (p : ℝ[X]) (hp : p.natDegree≤32) (lc : p.coeff 32≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → Computes (inputs ℝ) 6 (CubicTail.withCubic p b) := by
  refine ⟨cubicTailThreshold p,?_,six_products_large_cubic_explicit p hp lc⟩
  have k : certifiedCubic≠0 := by norm_num [certifiedCubic]
  have a : 1≤CubicTail.scaleFor p certifiedRadius := le_max_left ..
  exact mul_pos (abs_pos.mpr (mul_ne_zero k lc)) (pow_pos (by linarith) 29)

/-- Every assignment of all noncubic coefficients with a nonzero leading
term occurs in exactly-degree-32 programs on both cubic tails. -/
theorem six_products_match_non_cubic_coefficients (v : Fin 33→ℝ) (lead : v (Fin.last 32)≠0) :
    ∃ N : ℝ, 0<N ∧ ∀ b : ℝ, N < |b| → ∃ q : ℝ[X],
      q.natDegree=32 ∧ Computes (inputs ℝ) 6 q ∧
      ∀ i : Fin 33, q.coeff i = if i.val=3 then b else v i := by
  let p : ℝ[X] := ∑ j : Fin 33, C (v j)*X^j.val
  have entries (i : Fin 33) : p.coeff i=v i := by
    simp only [p,AddMonoidAlgebra.coeff_sum,sum_apply,coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ ne; simp [show i.val≠j.val from fun h=>ne (Fin.ext h.symm)]
    · simp
  have hp : p.natDegree≤32 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    simp only [p,AddMonoidAlgebra.coeff_sum,sum_apply,coeff_C_mul_X_pow]
    apply Finset.sum_eq_zero
    intro j _
    exact ite_eq_right (by omega : i≠j.val)
  have lc : p.coeff 32≠0 := (entries (Fin.last 32)) ▸ lead
  obtain ⟨N,hn,tail⟩ := six_products_large_cubic p hp lc
  refine ⟨N,hn,fun b hb => ⟨CubicTail.withCubic p b,?_,tail b hb,?_⟩⟩
  · apply Nat.le_antisymm
    · apply natDegree_le_iff_coeff_eq_zero.mpr
      intro i hi
      rw [CubicTail.withCubic_coeff,ite_eq_right (by omega : i≠3),coeff_eq_zero_of_natDegree_lt (hp.trans_lt hi)]
    · apply le_natDegree_of_ne_zero
      simpa only [CubicTail.withCubic_coeff,ite_eq_right (by decide : (32:ℕ)≠3)] using lc
  · intro i; rw [CubicTail.withCubic_coeff,entries]

#print axioms six_products_match_non_cubic_coefficients
#print axioms six_products_large_cubic_explicit
#print axioms six_products_large_cubic
end
end MultiplicationBudget
