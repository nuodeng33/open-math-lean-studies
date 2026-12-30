module

public import LogRank.JointSelectStep

/-! Tensorization under a single combinatorial hypothesis. No control of the density of the minority color is assumed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.JointSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
variable {s g ℓ : ℕ} {t ε : ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] {f : X → Y → Bool}

private theorem singleton {T : Type} [Subsingleton T] {i : T} {U : Finset T} (hi : i ∈ U) :
    U = {i} := by
  ext x
  rw [Subsingleton.elim x i]
  simp [hi]

theorem power (hf : Mixed f (2*m+6)) (hm : 64 ≤ m)
    {U : Finset (W X s)} {V : Finset (W Y s)} (hu : U.Nonempty) (hv : V.Nonempty)
    (z : W Bool s) {a : W X s → ℝ} {b : W Y s → ℝ} (ha : ∀ x, 0 ≤ a x)
    (hb : ∀ y, 0 ≤ b y) (ht : 0 ≤ t)
    (h : ∀ x ∈ U, ∀ y ∈ V, t * score z (RelayGrid.addr f x y) ≤ a x + b y) :
    (t*(3/4)^s)^m * (prop U*prop V) ≤ (av U a + av V b)^m := by
  induction s generalizing t with
  | zero =>
    obtain ⟨x,hx⟩ := hu
    obtain ⟨y,hy⟩ := hv
    have he : t ≤ a x + b y := by simpa [score] using h x hx y hy
    rw [singleton hx,singleton hy]
    simpa [prop,av,W] using (pow_le_pow_left₀ ht he m)
  | succ s ih =>
    obtain ⟨i,j,hi,hj,hv',hc⟩ := select hf (z 0) (wt_nn U) (price_nn ha)
      (wt_nn V) (price_nn hb) (wt_sum hu) (wt_sum hv) (price_sum U a) (price_sum V b)
    apply step_bound hm (prop_nn U) (prop_nn V) ht
      (add_nonneg (price_nn ha i) (price_nn hb j)) hv' hc
    rw [← tail_prop hu,← tail_prop hv]
    apply ih (tail_pos hi) (tail_pos hj) (fun r => z r.succ)
      (fun x => ha (Fin.cons i x)) (fun y => hb (Fin.cons j y))
      (mul_nonneg ht (by split <;> norm_num))
    intro x hx y hy
    have hl := h _ (mem_filter.mp hx).2 _ (mem_filter.mp hy).2
    rw [score_step,← mul_assoc] at hl
    exact hl

end LogRank.JointSelect
