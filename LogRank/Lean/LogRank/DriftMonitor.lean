module

public import LogRank.DriftRidge
public import LogRank.DriftBudget

/-! A single positive regularized residual form controls all later readings at all orders. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

variable {K : ℕ} {F : X → Y → Matrix (Key Z d) H ℝ} {T : X → Finset Y}
    {U : Matrix (Key V d) (Key Z d) ℝ} {φ : Morph w G z u z' d}
    {f : X → Y → Key Z d → ℝ} {a : X → Y → ℝ}

def coefficient (K d j : ℕ) : ℝ :=
  (normPrice d)^2 * (4*(2^j-1) * (((K:ℝ)^1000)⁻¹)^2)

def regularizer (K : ℕ) : ℝ := 9/(K:ℝ)^400

theorem identity (K : ℕ) :
    (((K:ℝ)^1000)⁻¹)^2 * regularizer K = (3/(K:ℝ)^1200)^2 := by
  rw [regularizer,div_pow,inv_pow,← pow_mul,← pow_mul,← div_eq_inv_mul,div_div,← pow_add]
  norm_num

theorem Closed.monitored (hD : 1 ≤ D) (hk : 0 < K)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 3/(K:ℝ)^1200)
    (ht : Closed φ U (fun x y => testColumn (f x y) (a x y)) F T D ((K:ℝ)^1000)⁻¹ ξ j)
    (x : X) (y : Y) (hy : y ∈ T x) :
    ∃ P : Op V d, Shrink (U * F x y) (regularizer K) P ∧
      ∀ (L : Type) [Fintype L] (A : Matrix (Key V d) L ℝ), Contractive A →
      (∀ i, A.col i ∈ pos u G (D • z') x) →
      ∀ (s : ℕ), s ≤ j → (s:ℝ) ≤ D →
        let q := damp V d D *ᵥ φ.op *ᵥ f x y
        en (read A (concat q q + a x y • q) s) ≤ coefficient K d j * penalty P A := by
  obtain ⟨P,hP⟩ := shrink_exists (U * F x y) (by unfold regularizer; positivity : 0 < regularizer K)
  refine ⟨P,hP,?_⟩
  intro L _ A hc hp s hs hh
  obtain ⟨C,hC,_⟩ := minimizing hP (identity K) A
  apply (ht.reading hD x y hy A hc hp C s hs hh).trans
  have hu : price ((K:ℝ)^1000)⁻¹ ξ C (A - U*F x y*C) ≤
      (((K:ℝ)^1000)⁻¹)^2 * penalty P A :=
    (add_le_add (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hξ hξ' 2) (Angle.mass_nn C)) le_rfl).trans hC.le
  unfold cost coefficient
  simp only [mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu
    (sub_nonneg.mpr (one_le_pow₀ (by norm_num)))) (by norm_num)) (sq_nonneg _)

end LogRank.Drift
