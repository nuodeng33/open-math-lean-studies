module

public import WideWeightedActivation.PhaseLoss
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section
namespace MultiplicationBudget.WideWeightedActivation
open Finset MeasureTheory WidePhasePacking
noncomputable section
open scoped Classical
set_option maxRecDepth 2048

def phi (P : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ z ∈ P, (w z : ℂ)*FrequencyPacking.phase (x*z)

def angle (P : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  (phi P w x).arg/(2*Real.pi)

def loss (w : ℕ → ℝ) (x alpha : ℝ) (z : ℕ) : ℝ :=
  w z*(1-Real.cos (2*Real.pi*(x*z-alpha)))

def rate (w : ℕ → ℝ) (B : ℕ → Finset ℕ) (q : ℕ) (k : ℕ) : ℝ :=
  cStar*q*(∑ z ∈ B k, w z)

lemma loss_nonneg {w : ℕ → ℝ} {x alpha : ℝ} {z : ℕ} (hw : 0 ≤ w z) :
    0 ≤ loss w x alpha z :=
  mul_nonneg hw (sub_nonneg.mpr (Real.cos_le_one _))

lemma rotated_phi (P : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    (‖phi P w x‖:ℂ) * FrequencyPacking.phase (angle P w x) = phi P w x := by
  unfold angle FrequencyPacking.phase
  have he : 2*Real.pi*((phi P w x).arg/(2*Real.pi)) = (phi P w x).arg := by
    field_simp
  rw [he,mul_comm Complex.I]
  exact Complex.norm_mul_exp_arg_mul_I _

lemma rotated_re (P : Finset ℕ) (w : ℕ → ℝ) (x : ℝ) :
    ∑ z ∈ P, w z * Real.cos (2*Real.pi*(x*z-angle P w x)) = ‖phi P w x‖ := by
  have hp : FrequencyPacking.phase (-angle P w x)*phi P w x = (‖phi P w x‖:ℂ) := by
    calc
      _ = FrequencyPacking.phase (-angle P w x)*((‖phi P w x‖:ℂ)*FrequencyPacking.phase (angle P w x)) :=
        congrArg (fun z => FrequencyPacking.phase (-angle P w x)*z) (rotated_phi P w x).symm
      _ = (‖phi P w x‖:ℂ)*(FrequencyPacking.phase (-angle P w x)*FrequencyPacking.phase (angle P w x)) := by ring
      _ = _ := by rw [← FrequencyPacking.phase_add,neg_add_cancel,FrequencyPacking.phase_zero,mul_one]
  unfold phi at hp
  rw [mul_sum] at hp
  have h := congrArg Complex.re hp
  simp only [Complex.re_sum,Complex.ofReal_re] at h
  refine (sum_congr rfl (fun z hz => ?_)).trans h
  rw [show FrequencyPacking.phase (-angle P w x)*((w z:ℂ)*FrequencyPacking.phase (x*z)) =
      (w z:ℂ)*FrequencyPacking.phase (x*z-angle P w x) by
        rw [← mul_assoc,mul_comm (FrequencyPacking.phase (-angle P w x)),mul_assoc,
          ← FrequencyPacking.phase_add]
        congr 2
        ring,
      Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,FrequencyPacking.phase_re]

lemma loss_identity (P : Finset ℕ) (w : ℕ → ℝ) (x : ℝ)
    (hw : ∑ z ∈ P, w z = 1) :
    ∑ z ∈ P, loss w x (angle P w x) z = 1-‖phi P w x‖ := by
  calc
    _ = (∑ z ∈ P,w z) - ∑ z ∈ P,w z * Real.cos (2*Real.pi*(x*z-angle P w x)) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro z hz
      unfold loss
      ring
    _ = _ := by rw [hw,rotated_re]

lemma failed_mass {B : Finset ℕ} {w : ℕ → ℝ} {theta x : ℝ}
    (bad : ¬good w theta B x) :
    ∑ z ∈ B, w z ≤ 2*∑ z ∈ B with ¬near theta (x*(z:ℕ)), w z := by
  classical
  let p := fun z : ℕ => near theta (x*z)
  have weak : ¬(∑ z ∈ B, w z) < 2*∑ z ∈ B with p z, w z :=
    fun h => bad ⟨_,filter_subset _ _,h,fun _ hz => (mem_filter.mp hz).2⟩
  have h := sum_filter_add_sum_filter_not B p w
  change _ ≤ 2*∑ z ∈ B with ¬p z, w z
  linarith [not_lt.mp weak]

lemma failed_loss {B : Finset ℕ} {w : ℕ → ℝ} {theta x alpha : ℝ}
    (hw : ∀ z ∈ B, 0 ≤ w z) (hcenter : ∃ m : ℤ, |alpha-theta-(m:ℝ)| ≤ tau/2)
    (hbad : ¬good w theta B x) :
    cStar*(∑ z ∈ B, w z) ≤ ∑ z ∈ B, loss w x alpha z := by
  classical
  let N := B.filter fun z : ℕ => ¬near theta (x*z)
  have hm := failed_mass hbad
  calc
    _ ≤ cStar*(2*∑ z ∈ N, w z) := mul_le_mul_of_nonneg_left hm cStar_nonneg
    _ = ∑ z ∈ N, (2*cStar)*w z := by rw [← mul_assoc,mul_comm cStar 2,mul_sum]
    _ ≤ ∑ z ∈ N, loss w x alpha z := by
      apply sum_le_sum
      intro z hz
      have h := rejected_loss hcenter (mem_filter.mp hz).2
      unfold loss
      rw [mul_comm (2*cStar)]
      exact mul_le_mul_of_nonneg_left h (hw z (mem_filter.mp hz).1)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun z hz _ => loss_nonneg (hw z hz))

lemma demand_bound (P U : Finset ℕ) (w : ℕ → ℝ) (B : ℕ → Finset ℕ) (q : ℕ)
    (x theta : ℝ) (hw : ∀ z ∈ P, 0 ≤ w z) (hm : ∑ z ∈ P, w z = 1)
    (hB : ∀ k ∈ U, B k ⊆ P) (hdis : (↑U : Set ℕ).PairwiseDisjoint B)
    (hcenter : ∃ m : ℤ, |angle P w x-theta-(m:ℝ)| ≤ tau/2) :
    demand w B theta (rate w B q) U x ≤ q*(1-‖phi P w x‖) := by
  classical
  let V := U.filter fun k => ¬good w theta (B k) x
  have hsub : (V.biUnion B) ⊆ P := by
    intro z hz
    obtain ⟨k,hk,hz⟩ := mem_biUnion.mp hz
    exact hB k (mem_filter.mp hk).1 hz
  have hd : (↑V : Set ℕ).PairwiseDisjoint B := by
    intro a ha b hb hab
    exact hdis (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab
  have hsum := sum_le_sum_of_subset_of_nonneg hsub (f:=loss w x (angle P w x))
    (fun z hz _ => loss_nonneg (hw z hz))
  rw [sum_biUnion hd,loss_identity P w x hm] at hsum
  change (∑ k ∈ V, cStar*q*(∑ z ∈ B k, w z)) ≤ _
  calc
    _ = (q:ℝ)*(∑ k ∈ V, cStar*(∑ z ∈ B k, w z)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro k hk
      ring
    _ ≤ (q:ℝ)*(∑ k ∈ V, ∑ z ∈ B k, loss w x (angle P w x) z) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact sum_le_sum fun k hk => failed_loss (fun z hz => hw z (hB k (mem_filter.mp hk).1 hz))
        hcenter (mem_filter.mp hk).2
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by positivity)

lemma bound_by_sum {I : Type} [Fintype I] (v : I → ℝ) (pos : ∀ i, 0 ≤ v i) (i : I) :
    v i ≤ ∑ j, v j := single_le_sum (f := v) (fun j _ => pos j) (mem_univ i)

theorem pointwise_bound (P U : Finset ℕ) (w : ℕ → ℝ) (B : ℕ → Finset ℕ) (q : ℕ)
    (x : ℝ) (hw : ∀ z ∈ P, 0 ≤ w z) (hm : ∑ z ∈ P, w z = 1)
    (hB : ∀ k ∈ U, B k ⊆ P) (hdis : (↑U : Set ℕ).PairwiseDisjoint B) :
    ‖phi P w x‖^q ≤ ∑ i : Mesh, kernel w B (center i) (rate w B q) U x := by
  obtain ⟨i,m,hi⟩ := mesh (angle P w x)
  have hd := demand_bound P U w B q x (center i) hw hm hB hdis ⟨m,hi⟩
  have hnorm := Real.add_one_le_exp (‖phi P w x‖-1)
  have hn : ‖phi P w x‖ ≤ Real.exp (‖phi P w x‖-1) := by linarith
  have h₁ : ‖phi P w x‖^q ≤ (Real.exp (‖phi P w x‖-1))^q := pow_le_pow_left₀ (norm_nonneg _) hn _
  rw [← Real.exp_natCast_mul] at h₁
  have h₂ : Real.exp ((q:ℝ)*(‖phi P w x‖-1)) ≤ kernel w B (center i) (rate w B q) U x := by
    unfold kernel
    exact Real.exp_le_exp.mpr (by linarith)
  have h₃ := bound_by_sum (fun j : Mesh => kernel w B (center j) (rate w B q) U x)
    (fun _ => Real.exp_nonneg _) i
  exact h₁.trans (h₂.trans h₃)

end
end MultiplicationBudget.WideWeightedActivation
