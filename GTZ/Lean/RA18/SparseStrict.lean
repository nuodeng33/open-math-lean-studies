module

public import RA18.SparseEquiv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Two equivalent variants of the compressed test. One uses unit total
weight and weak domination. The other uses strict inequalities on both
the total weight and every nonzero input direction. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight
open Matrix Finset
variable {ι : Type} [Fintype ι] {r : ℕ}

def SparseUnit (r : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ], r < Fintype.card κ → Fintype.card κ ≤ r * (r+1) / 2 →
    ∀ (A : Matrix κ (Fin r) ℝ) (w : κ → ℝ), Function.Injective A.mulVec →
      LinearIndependent ℝ (moment A) → (∀ i, 0 < w i) → ∑ i, w i = 1 → Selects A w

def SparseStrict (r : ℕ) : Prop :=
  ∀ {κ : Type} [Fintype κ], r < Fintype.card κ → Fintype.card κ ≤ r * (r+1) / 2 →
    ∀ (A : Matrix κ (Fin r) ℝ) (w : κ → ℝ), Function.Injective A.mulVec →
      LinearIndependent ℝ (moment A) → (∀ i, 0 < w i) → ∑ i, w i < 1 →
      ∃ I : Finset κ, I.card = r ∧ ∀ x : Fin r → ℝ, x ≠ 0 →
        ∑ i, w i * ((A *ᵥ x) i)^2 < ∑ i ∈ I, ((A *ᵥ x) i)^2

theorem strict_of_unit (h : SparseUnit r) : SparseStrict r := by
  intro κ _ h₁ h₂ A w ha hi hw ht
  have : Nonempty κ := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) h₁)
  let c := ∑ i, w i
  have hp : 0 < c := sum_pos (fun i _ => hw i) univ_nonempty
  have hu : ∑ i, c⁻¹ * w i = 1 := by rw [← mul_sum];exact inv_mul_cancel₀ hp.ne'
  obtain ⟨I,hI,hg⟩ := h h₁ h₂ A _ ha hi (fun i => mul_pos (by positivity) (hw i)) hu
  refine ⟨I,hI,fun x hx => ?_⟩
  have hx' : A *ᵥ x ≠ 0 := fun he => hx (ha (he.trans (A.mulVec_zero).symm))
  obtain ⟨i,hz⟩ := Function.ne_iff.mp hx'
  have hy : 0 < ∑ j, w j * ((A *ᵥ x) j)^2 :=
    (mul_pos (hw i) (sq_pos_of_ne_zero hz)).trans_le (single_le_sum
      (f := fun j => w j * ((A *ᵥ x) j)^2)
      (fun j _ => mul_nonneg (hw j).le (sq_nonneg _)) (mem_univ i))
  have he := hg x
  simp only [mul_assoc,← mul_sum] at he
  exact (lt_mul_of_one_lt_left hy (one_lt_inv₀ hp |>.mpr ht)).trans_le he

theorem sparse_of_strict (h : SparseStrict r) : Sparse r := by
  intro κ _ h₁ h₂ A w ha hi hw ht
  classical
  by_contra hn
  obtain ⟨t,hp,hu,hs⟩ := lower_cut A w hn univ
  have hc : ∑ i, t*w i < 1 := by
    rw [← mul_sum]
    exact (mul_le_of_le_one_right hp.le ht).trans_lt hu
  obtain ⟨I,hI,he⟩ := h h₁ h₂ A _ ha hi (fun i => mul_pos hp (hw i)) hc
  apply hs I (mem_univ I) hI
  intro x
  by_cases hx : x = 0
  · simp [hx]
  exact (he x hx).le

theorem sparse_iff_unit : Sparse r ↔ SparseUnit r := by
  refine ⟨?_,fun h => sparse_of_strict (strict_of_unit h)⟩
  intro h κ _ h₁ h₂ A w ha hi hw ht
  exact h h₁ h₂ A w ha hi hw ht.le

theorem sparse_iff_strict : Sparse r ↔ SparseStrict r :=
  ⟨fun h => strict_of_unit (sparse_iff_unit.mp h),sparse_of_strict⟩

theorem original_iff_unit : Original ↔ ∀ r : ℕ, 1 ≤ r → SparseUnit r := by
  rw [original_iff_sparse]
  exact forall_congr' fun _ => forall_congr' fun _ => sparse_iff_unit

theorem original_iff_strict : Original ↔ ∀ r : ℕ, 1 ≤ r → SparseStrict r := by
  rw [original_iff_sparse]
  exact forall_congr' fun _ => forall_congr' fun _ => sparse_iff_strict

end RA18.Weight
