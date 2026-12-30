module

public import LogRank.EchoSupport

/-! Rank stability makes every prescribed pattern on a nonempty
linear support rare. The prescribed values can vary across columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Echo

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
variable {X Y Z E I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}


variable [Fintype X] [Fintype Y]

theorem patch (g : X → Y → Bool) (U : Finset X) (V : Finset Y)
    (w : Y → Bool) (hw : ∀ i ∈ U, ∀ j ∈ V, g i j = w j) :
    stableRank (block g U V) ≤ 1 := by
  refine max_le le_rfl ?_
  rw [← Matrix.finrank_span_range_row]
  let u : ↥V → ℝ := fun j => if w j then 1 else 0
  have hh : Set.range (bitMatrix (block g U V)).row ⊆ {u} := by
    rintro _ ⟨i,rfl⟩
    apply Set.mem_singleton_iff.mpr
    funext j
    simp [Matrix.row, block, hw i i.property j j.property,u]
  exact (Submodule.finrank_mono (Submodule.span_mono (R := ℝ) hh)).trans
    (by simpa using finrank_span_le_card (R := ℝ) ({u} : Set (↥V → ℝ)))

theorem prescribed (hs : Stable f d (a+1)) (hr : 2 ≤ (bitMatrix f).rank)
    {U : Finset X} {V : Finset Y}
    (hv : Exposes (bitMatrix (Function.swap f)) univ V)
    (w : Y → Bool) (hw : ∀ i ∈ U, ∀ j ∈ V, f i j = w j) :
    U.card * (bitMatrix f).rank^a ≤ Fintype.card X := by
  have hv' : Fintype.card Y ≤ V.card * (bitMatrix f).rank := by
    simpa only [swap_rank] using support hs.swap (Nat.succ_pos a) (by rwa [swap_rank]) hv
  have h := (hs.rank U V).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (patch f U V w hw) _))
  rw [show stableRank f = (bitMatrix f).rank from max_eq_right (by omega),
      one_pow,mul_one,pow_succ] at h
  let _ := hs.right
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := Y))
  exact (Nat.mul_le_mul_left _ hv').trans (by convert h using 1; ring)

end LogRank.Echo
