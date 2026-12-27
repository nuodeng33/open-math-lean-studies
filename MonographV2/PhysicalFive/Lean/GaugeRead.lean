import GaugeProgram
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! A chart for ordinary coefficients at every positive leading multiplier.
The last two entries are the translation and the logarithm of the multiplier. -/
namespace MF25.OrdinaryGauge
open StructureCompetition Physical45 Polynomial IsolatedGaps
open scoped Polynomial
noncomputable section
set_option maxRecDepth 5000
set_option maxHeartbeats 950000

def body (y : Center) (τ : ℝ) (v : Ambient) : ℝ[X] :=
  y.origin + rebuild y.t (fun i => if i.val < 43 then τ^(i.val % 4) * v i else 0)

def realize (y : Center) (τ : ℝ) (v : Ambient) : ℝ[X] :=
  taylor (v 43) (C (Real.exp (v 44)) * body y τ v)

def forward (y : Center) (τ : ℝ) (v : Ambient) : Ambient :=
  coordinates 45 (realize y τ v)

def backward (y : Center) (τ : ℝ) (P : Ambient) : Ambient :=
  fun i => if i.val < 43 then
    entry y.a y.b y.c i.val (reduced P-y.origin)/τ^(i.val % 4)
    else if i.val = 43 then -translation P else Real.log (P 44)

theorem body_head (y : Center) (τ : ℝ) (v : Ambient) :
    (body y τ v).natDegree ≤ 44 ∧ (body y τ v).coeff 44 = 1 ∧ (body y τ v).coeff 43 = 0 := by
  let u : Ambient := fun i => if i.val < 43 then τ^(i.val % 4) * v i else 0
  have high (j : ℕ) (hj : 43 ≤ j) : (rebuild y.t u).coeff j = 0 := by
    change (∑ i : Fin 45, u i • row y.t i.val).coeff j = 0
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : i.val < 43
    · rw [smul_eq_C_mul,coeff_C_mul]
      exact mul_eq_zero_of_right _ (row_lower y.a y.b y.c (by omega))
    simp [u,h]
  refine ⟨(natDegree_add_le ..).trans (max_le y.origin_top.1.le
    (Nat.le_of_lt_succ (rebuild_height y.a y.b y.c u))),?_⟩
  change (y.origin + rebuild y.t u).coeff 44 = 1 ∧ (y.origin + rebuild y.t u).coeff 43 = 0
  rw [coeff_add,coeff_add,high 44 (by decide),high 43 le_rfl,y.origin_high.1,y.origin_high.2,
    add_zero,add_zero]
  exact ⟨rfl,rfl⟩

theorem realize_degree (y : Center) (τ : ℝ) (v : Ambient) :
    (realize y τ v).natDegree ≤ 44 := by
  rw [realize,natDegree_taylor]
  exact (natDegree_C_mul_le ..).trans (body_head y τ v).1

theorem make_forward (y : Center) (τ : ℝ) (v : Ambient) :
    make (forward y τ v) = realize y τ v :=
  make_inv (Nat.lt_succ_of_le (realize_degree y τ v))

theorem forward_pair (y : Center) (τ : ℝ) (v : Ambient) :
    forward y τ v 44 = Real.exp (v 44) ∧ -translation (forward y τ v) = v 43 := by
  have ht : (C (Real.exp (v 44)) * body y τ v).natDegree ≤ 44 :=
    (natDegree_C_mul_le ..).trans (body_head y τ v).1
  obtain ⟨hi,lo⟩ := top_shift ht (v 43)
  rw [coeff_C_mul,(body_head y τ v).2.1,mul_one] at hi
  rw [coeff_C_mul,coeff_C_mul,(body_head y τ v).2.2,(body_head y τ v).2.1,mul_one,mul_zero,
    zero_add] at lo
  have h₁ : forward y τ v 44 = Real.exp (v 44) := hi
  have h₂ : forward y τ v 43 = 44 * Real.exp (v 44) * v 43 := lo
  refine ⟨h₁,?_⟩
  rw [translation,h₁,h₂]
  field_simp

theorem reduced_forward (y : Center) (τ : ℝ) (v : Ambient) :
    reduced (forward y τ v) = body y τ v := by
  obtain ⟨h₁,h₂⟩ := forward_pair y τ v
  rw [reduced,h₁,make_forward,realize,← h₂,taylor_taylor]
  rw [add_neg_cancel,taylor_zero]
  rw [← smul_eq_C_mul,inv_smul_smul₀ (Real.exp_pos _).ne']

theorem inverse_forward (y : Center) {τ : ℝ} (ht : τ ≠ 0) (v : Ambient) :
    backward y τ (forward y τ v) = v := by
  obtain ⟨hd,hm⟩ := forward_pair y τ v
  funext i
  unfold backward
  by_cases hi : i.val < 43
  · rw [ite_eq_left hi,reduced_forward,body,add_sub_cancel_left,entry_fin]
    change extract y.a y.b y.c
      (rebuild (quartic y.a y.b y.c) (fun j => if j.val < 43 then τ^(j.val % 4)*v j else 0)) i /
        τ^(i.val % 4) = v i
    rw [extract_rebuild,ite_eq_left hi,mul_div_cancel_left₀ _ (pow_ne_zero _ ht)]
  rw [ite_eq_right hi]
  split
  next he =>
    rw [hm]
    exact congrArg v (Fin.ext he.symm)
  next he =>
    rw [hd,Real.log_exp]
    exact congrArg v (Fin.ext (by omega))

theorem forward_inverse (y : Center) {τ : ℝ} (ht : τ ≠ 0) (P : Ambient) (hp : 0 < P 44) :
    forward y τ (backward y τ P) = P := by
  let v := backward y τ P
  obtain ⟨bd,hi,lo⟩ := reduced_head P hp.ne'
  have cut : (reduced P-y.origin).natDegree ≤ 42 :=
    top_difference bd y.origin_top.1.le (hi.trans y.origin_high.1.symm)
      (lo.trans y.origin_high.2.symm)
  have eq : (fun i : Fin 45 => if i.val < 43 then τ^(i.val % 4)*v i else 0) =
      extract y.a y.b y.c (reduced P-y.origin) := by
    funext i
    rw [← entry_fin]
    by_cases he : i.val < 43
    · simp only [v,backward,ite_eq_left he]
      exact mul_div_cancel₀ _ (pow_ne_zero _ ht)
    rw [ite_eq_right he,entry_high _ _ _ (by omega)]
  have hbody : body y τ v = reduced P := by
    rw [body,eq]
    change y.origin + rebuild (quartic y.a y.b y.c) (extract y.a y.b y.c (reduced P-y.origin)) = _
    rw [rebuild_extract _ _ _ (by omega),add_sub_cancel]
  have he : realize y τ v = make P := by
    have a : v 44 = Real.log (P 44) := rfl
    have b : v 43 = -translation P := rfl
    rw [realize,a,b,hbody,Real.exp_log hp,undo_reduced P hp.ne']
  funext i
  change (realize y τ v).coeff i.val = P i
  rw [he,make_get]

#print axioms body_head
#print axioms reduced_forward
#print axioms inverse_forward
#print axioms forward_inverse
end
end MF25.OrdinaryGauge
