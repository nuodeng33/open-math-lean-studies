module

public import MatrixCertificates.Degree31BoundaryCube
public import MatrixCertificates.MultiplicationDichotomy
public import MatrixCertificates.Degree31Result

@[expose] public section

/-! The degree-31 boundary of the ambient degree-32 output space.
If a coefficient cube about X^32+X^31 is realized, small nonzero leading
perturbations of *each* degree-31 polynomial are realized exactly.
The input dilation may have either sign. -/
namespace MultiplicationBudget.Degree31Border
open Polynomial Filter Topology
noncomputable section

def anchor : ℝ[X] := X^32+X^31
def perturb (q : ℝ[X]) (s : ℝ) : ℝ[X] := C s*X^32+q
def coords (q : ℝ[X]) : Fin 33→ℝ := fun i=>q.coeff i

def Cube (ε : ℝ) : Prop :=
  ∀ p : ℝ[X], p.natDegree≤32 → (∀ i : Fin 33, |anchor.coeff i-p.coeff i| ≤ ε) →
    Computes (inputs ℝ) 6 p

/-- This scale depends only on the lower coefficients and the degree-31
leading coefficient. The normalized lower coefficients shrink by at least
one power of the input rescaling. -/
def scaleFor (q : ℝ[X]) (ε : ℝ) : ℝ :=
  max 1 (Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 31 => |q.coeff i/q.coeff 31| / ε))

def radius (q : ℝ[X]) (ε : ℝ) : ℝ := |q.coeff 31| / scaleFor q ε

private theorem nonzero31 (q : ℝ[X]) (hq : q.natDegree=31) : q.coeff 31≠0 := by
  rw [←hq,coeff_natDegree]
  exact leadingCoeff_ne_zero.mpr (by intro z; simp [z] at hq)

theorem radius_pos (q : ℝ[X]) (hq : q.natDegree=31) (ε : ℝ) : 0<radius q ε := by
  apply div_pos (abs_pos.mpr (nonzero31 q hq))
  exact (by norm_num : (0:ℝ)<1).trans_le (le_max_left ..)

theorem perturb_degree (q : ℝ[X]) (hq : q.natDegree=31) (s : ℝ) (hs : s≠0) :
    (perturb q s).natDegree=32 := by
  have main : (C s*X^32).natDegree=32 := natDegree_C_mul_X_pow 32 s hs
  exact (natDegree_add_eq_left_of_natDegree_lt (by rw [hq,main]; decide)).trans main

/-- For t=s/L, with L the degree-31 leading coefficient, the normalized
polynomial has leading pair (1,1); lower rows are (q_i/L)t^(31-i). -/
theorem small_leading_of_cube {ε : ℝ} (eps : 0<ε) (cube : Cube ε)
    (q : ℝ[X]) (hq : q.natDegree=31) (s : ℝ) (hs : s≠0) (small : |s| < radius q ε) :
    Computes (inputs ℝ) 6 (perturb q s) := by
  let L := q.coeff 31
  let A := scaleFor q ε
  let t := s/L
  have nz : L≠0 := nonzero31 q hq
  have nt : t≠0 := div_ne_zero hs nz
  have sa : 1≤A := le_max_left ..
  have pa : 0<A := by linarith
  have ht : |t| < 1/A := by
    change |s/L| < 1/A
    rw [abs_div,div_lt_div_iff₀ (abs_pos.mpr nz) pa,one_mul]
    exact (lt_div_iff₀ pa).mp small
  have one : |t|≤1 := ht.le.trans ((one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) sa).trans (by norm_num))
  let p := (X^32:ℝ[X])+(t^31/L) • q.comp (C t⁻¹*X)
  have cf (i : ℕ) : p.coeff i=(X^32:ℝ[X]).coeff i+(t^31/L)*(q.coeff i*t⁻¹^i) := by
    simp only [p,coeff_add,AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,comp_C_mul_X_coeff]
  have below (i : ℕ) (hi : i≤31) : p.coeff i=q.coeff i/L*t^(31-i) := by
    rw [cf,coeff_X_pow,ite_eq_right (by omega : i≠32),zero_add,inv_pow]
    have poweq : t^(31-i)*t^i=t^31 := by rw [←pow_add,Nat.sub_add_cancel hi]
    rw [←poweq]; field_simp
  have upper : p.natDegree≤32 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    rw [cf,coeff_X_pow,ite_eq_right (by omega : i≠32),coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree < i),
      zero_mul,mul_zero,add_zero]
  have exactP : Computes (inputs ℝ) 6 p := by
    apply cube p upper
    intro i
    by_cases top : i.val=32
    · have q32 := coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<32)
      rw [cf]; norm_num [anchor,coeff_add,coeff_X_pow,top,q32,eps.le]
    have le : i.val≤31 := by omega
    rw [below i le]
    by_cases high : i.val=31
    · simp [anchor,high,coeff_X_pow,L,nonzero31 q hq,eps.le]
    have power : |t| ^(31-i.val)≤ |t| := by
      simpa only [pow_one] using (pow_le_pow_of_le_one (abs_nonneg t) one (m:=1) (n:=31-i.val) (by omega))
    have i31 : i.val<31 := by omega
    let f (j : Fin 31) := |q.coeff j/L| / ε
    have maxB : f ⟨i.val,i31⟩ ≤ Finset.univ.sup' Finset.univ_nonempty f := Finset.le_sup' _ (Finset.mem_univ _)
    have bound : |q.coeff i/L| ≤ ε*A := (div_le_iff₀' eps).mp (maxB.trans (le_max_right _ _))
    have prod : ε*A* |t| ≤ ε := by
      calc ε*A* |t| = ε*(|t| * A) := by ring
           _ ≤ ε*1 := mul_le_mul_of_nonneg_left ((lt_div_iff₀ pa).mp ht).le eps.le
           _ = _ := mul_one _
    simp only [anchor,coeff_add,coeff_X_pow,ite_eq_right top,ite_eq_right high,add_zero,zero_sub,abs_neg,abs_mul,abs_pow]
    exact (mul_le_mul bound power (pow_nonneg (abs_nonneg _) _) (mul_nonneg eps.le pa.le)).trans prod
  have program := (exactP.rescaleInput t).scaleOutput (L/t^31)
  have recover : (L/t^31) • p.comp (C t*X)=perturb q s := by
    ext i
    simp only [AddMonoidAlgebra.coeff_smul_apply,smul_eq_mul,comp_C_mul_X_coeff,cf,perturb,coeff_add,coeff_C_mul_X_pow,coeff_X_pow]
    by_cases eq : i=32
    · subst i
      have q32 := coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<32)
      simp only [ite_true,q32,zero_mul,mul_zero,add_zero,one_mul]
      have ident : L*t=s := by dsimp [t]; field_simp
      rw [←ident]
      field_simp
    · simp only [ite_eq_right eq,zero_add,inv_pow]
      field_simp
  rw [recover] at program
  exact program

theorem degree31_mem_closure_of_cube {ε : ℝ} (eps : 0<ε) (cube : Cube ε)
    (q : ℝ[X]) (hq : q.natDegree=31) : coords q∈closure (Upper.coefficientOutputs 32) := by
  apply Metric.mem_closure_iff.mpr
  intro r hr
  let s := min (radius q ε) r / 2
  have pos : 0<s := div_pos (lt_min (radius_pos q hq ε) hr) (by norm_num)
  have small : |s| < radius q ε := by rw [abs_of_pos pos]; exact (half_lt_self (lt_min (radius_pos q hq ε) hr)).trans_le (min_le_left ..)
  have close : |s| < r := by rw [abs_of_pos pos]; exact (half_lt_self (lt_min (radius_pos q hq ε) hr)).trans_le (min_le_right ..)
  have prog := small_leading_of_cube eps cube q hq s pos.ne' small
  refine ⟨coords (perturb q s),⟨perturb q s,6,le_rfl,prog,perturb_degree q hq s pos.ne',fun _=>rfl⟩,?_⟩
  apply (dist_pi_lt_iff hr).mpr
  intro i
  rw [Real.dist_eq]
  simp only [coords,perturb,coeff_add,coeff_C_mul_X_pow,sub_add_cancel_right,abs_neg]
  by_cases eq : i.val=32 <;> simp [eq,hr,close]

theorem leading_zero_hyperplane_of_cube {ε : ℝ} (eps : 0<ε) (cube : Cube ε)
    (v : Fin 33→ℝ) (last : v (Fin.last 32)=0) : v∈closure (Upper.coefficientOutputs 32) := by
  have top31 (w : Fin 33→ℝ) (a : w (Fin.last 32)=0) (b : w 31≠0) :
      w∈closure (Upper.coefficientOutputs 32) := by
    let q := Degree30.readPoly (List.ofFn w)
    have entries (j : Fin 33) : q.coeff j=w j := by
      change (Degree30.readPoly (List.ofFn w)).coeff j=_
      rw [Degree30.read_coeff,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt)]
      simp only [Option.getD_some,List.getElem_ofFn]
    have degree : q.natDegree=31 := by
      apply Nat.le_antisymm
      · apply natDegree_le_iff_coeff_eq_zero.mpr
        intro i hi
        by_cases h : i=32
        · subst i; exact (entries (Fin.last 32)).trans a
        · change (Degree30.readPoly (List.ofFn w)).coeff i=0
          rw [Degree30.read_coeff,List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]; rfl
      · exact le_natDegree_of_ne_zero ((entries 31) ▸ b)
    have eq : coords q=w := funext entries
    rw [←eq]; exact degree31_mem_closure_of_cube eps cube q degree
  by_cases h : v 31≠0
  · exact top31 v last h
  · have v31 : v 31=0 := not_not.mp h
    rw [←closure_closure (s:=Upper.coefficientOutputs 32)]
    apply Metric.mem_closure_iff.mpr
    intro r hr
    let w := Function.update v (31:Fin 33) (r/2)
    have wl : w (Fin.last 32)=0 := by simpa [w,Function.update_of_ne (show Fin.last 32≠31 by decide)] using last
    have wn : w 31≠0 := by simp [w,ne_of_gt (by linarith : 0<r/2)]
    refine ⟨w,top31 w wl wn,(dist_pi_lt_iff hr).mpr ?_⟩
    intro i
    by_cases e : i=31
    · subst i; simp [w,Real.dist_eq,v31,abs_of_pos (by linarith : 0<r/2)]; linarith
    · simp [w,Function.update_of_ne e,hr]

/-- An ordinary Euclidean neighborhood is enough to obtain the cube input.
This formulation does not require a uniform radius across different q. -/
theorem small_leading_of_neighborhood
    (localCover : ∃ U ∈ 𝓝 (coords anchor), ∀ p : ℝ[X], p.natDegree≤32 → coords p∈U →
      Computes (inputs ℝ) 6 p) (q : ℝ[X]) (hq : q.natDegree=31) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s : ℝ, s≠0 → |s| < δ →
      (perturb q s).natDegree=32 ∧ Computes (inputs ℝ) 6 (perturb q s) := by
  obtain ⟨U,hu,covers⟩ := localCover
  obtain ⟨r,hr,incl⟩ := Metric.mem_nhds_iff.mp hu
  have eps : 0<r/2 := by linarith
  have cube : Cube (r/2) := by
    intro p degree near
    apply covers _ degree (incl ?_)
    apply (dist_pi_lt_iff hr).mpr
    intro i
    rw [Real.dist_eq,abs_sub_comm]
    exact (near i).trans_lt (half_lt_self hr)
  exact ⟨radius q (r/2),radius_pos q hq _,fun s hs sm =>
    ⟨perturb_degree q hq s hs,small_leading_of_cube eps cube q hq s hs sm⟩⟩

#print axioms small_leading_of_neighborhood
#print axioms small_leading_of_cube
#print axioms leading_zero_hyperplane_of_cube
end
end MultiplicationBudget.Degree31Border

namespace MultiplicationBudget
open Polynomial Filter Topology
noncomputable section

def degree31PerturbationRadius (q : ℝ[X]) : ℝ :=
  Degree31Border.radius q ((1:ℝ)/2^38)

/-- Both signed leading-coefficient perturbations are computed by actual
six-product programs, with every lower coefficient of q fixed. -/
theorem six_products_small_leading
    (q : ℝ[X]) (hq : q.natDegree=31)
    (s : ℝ) (hs : s≠0) (hsmall : |s| < degree31PerturbationRadius q) :
    (C s*X^32+q).natDegree=32 ∧ Computes (inputs ℝ) 6 (C s*X^32+q) :=
  ⟨Degree31Border.perturb_degree q hq s hs,
    Degree31Border.small_leading_of_cube (by norm_num : (0:ℝ)<1/2^38) six_products_near_degree31_boundary q hq s hs hsmall⟩

theorem degree31_ambient_border
    (q : ℝ[X]) (hq : q.natDegree=31) :
    ∃ δ : ℝ, 0<δ ∧ ∀ s : ℝ, s≠0 → |s| < δ →
      (C s*X^32+q).natDegree=32 ∧ Computes (inputs ℝ) 6 (C s*X^32+q) :=
  ⟨degree31PerturbationRadius q,Degree31Border.radius_pos q hq _,six_products_small_leading q hq⟩

/-- The full boundary hyperplane is included in the ambient closure of
six-product degree-32 outputs, including its degree-at-most-30 subspaces. -/
theorem leading_zero_hyperplane_in_degree32_closure :
    {v : Fin 33→ℝ | v (Fin.last 32)=0} ⊆ closure (Upper.coefficientOutputs 32) :=
  fun v h=>Degree31Border.leading_zero_hyperplane_of_cube (by norm_num : (0:ℝ)<1/2^38) six_products_near_degree31_boundary v h

/-- The same polynomial requires seven exact gates and is an ambient
coefficient limit of exactly-degree-32 six-product programs. -/
theorem degree31_cost_and_ambient_closure
    (q : ℝ[X]) (hq : q.natDegree=31) :
    (Computes (inputs ℝ) 7 q ∧ ∀ n, Computes (inputs ℝ) n q → 7≤n) ∧
      Degree31Border.coords q∈closure (Upper.coefficientOutputs 32) :=
  ⟨minimal_cost_degree_thirty_one q hq,Degree31Border.degree31_mem_closure_of_cube
    (by norm_num : (0:ℝ)<1/2^38) six_products_near_degree31_boundary q hq⟩

/-- Near any exact degree-31 coefficient vector, *every* neighbor with
nonzero degree-32 coefficient is itself an exact six-product output. The
neighborhood is uniform over simultaneous changes to all coefficients. -/
theorem degree31_neighborhood_exact (v : Fin 33→ℝ) (h32 : v (Fin.last 32)=0) (h31 : v 31≠0) :
    ∃ r : ℝ, 0<r ∧ ∀ w : Fin 33→ℝ, dist w v < r → w (Fin.last 32)≠0 →
        w ∈ Upper.coefficientOutputs 32 := by
  let ε : ℝ := 1/2^38
  have eps : 0<ε := by norm_num [ε]
  let lower (i : Fin 31) : Fin 33 := ⟨i.val,by omega⟩
  let f (i : Fin 31) := |v (lower i)/v 31| / ε
  let A := max 1 (Finset.univ.sup' Finset.univ_nonempty f)+1
  have posA : 1≤A := by dsimp only [A]; linarith [le_max_left 1 (Finset.univ.sup' Finset.univ_nonempty f)]
  have a0 : 0<A := by linarith
  have aDom (i : Fin 31) : |v (lower i)| < (ε*A)* |v 31| := by
    have ih : f i ≤ Finset.univ.sup' Finset.univ_nonempty f := Finset.le_sup' _ (Finset.mem_univ i)
    have gt : f i<A := by dsimp only [A]; linarith [le_max_right 1 (Finset.univ.sup' Finset.univ_nonempty f)]
    change |v (lower i)/v 31| / ε < A at gt
    rw [abs_div,div_lt_iff₀ eps,div_lt_iff₀ (abs_pos.mpr h31)] at gt
    simpa only [mul_comm ε A] using gt
  have near0 : ∀ᶠ w : Fin 33→ℝ in 𝓝 v, |w (Fin.last 32)| * A < |w 31| := by
    apply (isOpen_lt (((continuous_apply (Fin.last 32)).abs).mul continuous_const)
      ((continuous_apply 31).abs)).mem_nhds
    change |v (Fin.last 32)| * A < |v 31|
    rw [h32,abs_zero,zero_mul]; exact abs_pos.mpr h31
  have near1 : ∀ᶠ w : Fin 33→ℝ in 𝓝 v, ∀ i : Fin 31, |w (lower i)| < (ε*A)* |w 31| :=
    eventually_all.mpr fun i => (isOpen_lt (continuous_apply (lower i)).abs
      (continuous_const.mul (continuous_apply 31).abs)).mem_nhds (aDom i)
  obtain ⟨r,hr,inside⟩ := Metric.mem_nhds_iff.mp (near0.and near1)
  refine ⟨r,hr,?_⟩
  intro w dist sw
  obtain ⟨sbound,coeffs⟩ := inside (Metric.mem_ball.mpr dist)
  have lead : w 31≠0 := abs_pos.mp ((mul_nonneg (abs_nonneg _) a0.le).trans_lt sbound)
  let vals (j : Fin 32) := w ⟨j.val,by omega⟩
  let q := Degree30.readPoly (List.ofFn vals)
  have co (j : Fin 32) : q.coeff j=vals j := by
    change (Degree30.readPoly (List.ofFn vals)).coeff j=_
    rw [Degree30.read_coeff,List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact j.isLt)]
    simp only [Option.getD_some,List.getElem_ofFn]
  have lim : q.natDegree≤31 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i hi
    change (Degree30.readPoly (List.ofFn vals)).coeff i=0
    rw [Degree30.read_coeff,List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]; rfl
  have q31 : q.coeff 31=w 31 := co 31
  have d : q.natDegree=31 := Nat.le_antisymm lim (le_natDegree_of_ne_zero (q31 ▸ lead))
  have scale : Degree31Border.scaleFor q ε ≤ A := by
    apply max_le posA
    apply Finset.sup'_le
    intro j _
    have c : q.coeff j=w (lower j) := co ⟨j.val,by omega⟩
    rw [c,q31,abs_div,div_le_iff₀ eps,div_le_iff₀ (abs_pos.mpr lead)]
    simpa only [mul_comm ε A] using (coeffs j).le
  have scalePos : 0<Degree31Border.scaleFor q ε :=
    (by norm_num : (0:ℝ)<1).trans_le (le_max_left ..)
  have small : |w (Fin.last 32)| < degree31PerturbationRadius q := by
    change |w (Fin.last 32)| < |q.coeff 31| / Degree31Border.scaleFor q ε
    rw [q31,lt_div_iff₀ scalePos]
    exact (mul_le_mul_of_nonneg_left scale (abs_nonneg _)).trans_lt sbound
  obtain ⟨deg,prog⟩ := six_products_small_leading q d (w (Fin.last 32)) sw small
  refine ⟨_,6,le_rfl,prog,deg,?_⟩
  intro i
  rw [coeff_add,coeff_C_mul_X_pow]
  by_cases top : i.val=32
  · have eq : i=Fin.last 32 := Fin.ext top
    subst i
    simp only [Fin.val_last,ite_true,coeff_eq_zero_of_natDegree_lt (by omega : q.natDegree<32),add_zero]
  · rw [ite_eq_right top,zero_add]
    exact (co ⟨i.val,by omega⟩).symm

#print axioms degree31_neighborhood_exact
#print axioms six_products_small_leading
#print axioms degree31_ambient_border
#print axioms leading_zero_hyperplane_in_degree32_closure
#print axioms degree31_cost_and_ambient_closure

end
end MultiplicationBudget
