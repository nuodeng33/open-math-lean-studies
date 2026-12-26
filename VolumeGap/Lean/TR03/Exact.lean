module

public import TR03.Rotation
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Scaling and relabelling the full precision recovers a grouped matrix.
The diagonal shift is used only to choose the smaller orientation. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι γ κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
  [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

theorem gram_add (l : κ → ℝ) (a : ℝ) (V : Ortho κ) :
    gram (fun i => l i + a) V = gram l V + a • (1 : Sq κ) := by
  have he : diagonal (fun i => l i + a) = diagonal l + a • (1 : Sq κ) := by
    ext i j
    by_cases h : i = j <;> simp [h]
  rw [gram,he,Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.mul_one,orth]
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem Grouped.pull {A : Sq κ} {H : Sq ι} {q : ι → Option κ} {a : ℝ}
    (hg : Grouped H A q a) {σ : Type*} (f : σ → ι) :
    Grouped (H.submatrix f f) A (q ∘ f) a := by
  exact ⟨fun _ => hg.extra _,fun _ => hg.diag _,fun _ _ => hg.cross _ _,fun _ _ => hg.same _ _⟩

namespace Flat
variable {z : γ} (W : Flat z) (V : Ortho κ) (l : Space γ κ ν → ℝ)

def shifted (z : γ) (l : Space γ κ ν → ℝ) (a : ℝ) (b : κ) := topSpec z l b + a

theorem grouped_raw (hl : Positive l) {a : ℝ}
    (he : ∀ j, (Fintype.card γ : ℝ)*l (.inr j) ≤ a)
    (hc : ∀ b, contrast z l b ≤ a) :
    Grouped (Matrix.of (weight l (raw W V))) (gram (shifted z l a) V) label a := by
  unfold shifted
  rw [gram_add]
  constructor
  · rintro (⟨u,b⟩|j) h
    · contradiction
    simpa only [of_apply,out_weight,ite_true] using he j
  · rintro (⟨u,b⟩|j) d h
    · obtain rfl := Option.some.inj (show some b = some d from h)
      rw [of_apply,block_weight,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,
        smul_eq_mul,mul_one,ite_eq_left rfl,noise_diag]
      exact add_le_add_right (hc _) _
    contradiction
  · rintro (⟨u,b⟩|i) (⟨v,d⟩|j) g k hb hd hne <;> try contradiction
    obtain rfl := Option.some.inj (show some b = some g from hb)
    obtain rfl := Option.some.inj (show some d = some k from hd)
    rw [of_apply,block_weight,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_ne hne,
      smul_eq_mul,mul_zero,ite_eq_right hne]
  · rintro (⟨u,b⟩|i) (⟨v,d⟩|j) g hb hd <;> try contradiction
    obtain rfl := Option.some.inj (show some b = some g from hb)
    obtain rfl := Option.some.inj (show some d = some b from hd)
    simp only [of_apply,block_weight,ite_true]
    linarith only [W.noise_le l hl u v d, hc d]

include W in
theorem lift (e : Space γ κ ν ≃ ι) {p : ι → ℝ} (hp : Positive p) {a : ℝ}
    (he : ∀ j, (Fintype.card γ : ℝ)*p (e (.inr j)) ≤ a)
    (hc : ∀ b, contrast z (p ∘ e) b ≤ a) :
    ∃ U : Ortho ι, Grouped ((Fintype.card γ : ℝ) • gram p U)
        (gram (shifted z (p ∘ e) a) V) (label ∘ e.symm) a := by
  have ht : 0 < (Fintype.card γ : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨z⟩)
  obtain ⟨U,hU⟩ := realize_rotation ht (W.scale_orth V) e
  have hg := W.grouped_raw V (p ∘ e) (fun i => hp (e i)) he hc
  have hu : (Fintype.card γ : ℝ) • gram p U =
      (Matrix.of (weight (p ∘ e) (raw W V))).submatrix e.symm e.symm := by
    ext x y
    exact hU p x y
  exact ⟨U,hu.symm ▸ hg.pull e.symm⟩

end Flat
end TR03
