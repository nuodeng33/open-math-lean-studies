module

public import LogRank.ShiftMiss
public import LogRank.ShiftPolynomial

/-! Fixed difference degree and preimages of the disagreement set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable {T : I → Y → Y} {f : X → Y → Bool}

/-- A single fixed family of maps is used at every level. -/
def FixedDegree (T : I → Y → Y) : ℕ → (X → Y → Bool) → Prop
  | 0, g => ∀ x y z, g x y = g x z
  | d+1, g => ∀ i, FixedDegree T d (change (T i) g)

omit [Fintype X] in
theorem degree_binary {σ : Type} {g : X → (σ → ZMod 2) → Bool}
    (hg : PolynomialRows d g) :
    FixedDegree (fun t y : σ → ZMod 2 => y+t) d g := by
  induction d generalizing g with
  | zero =>
    rw [FixedDegree]
    intro x y z
    obtain ⟨p,hp,he⟩ := hg x
    have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
    apply value_injective
    rw [← he,← he,hc,MvPolynomial.eval_C,MvPolynomial.eval_C]
  | succ d ih =>
    rw [FixedDegree]
    exact fun v => ih (reduce_degree hg v)

theorem reaches [Nonempty I] (ht : Uniform T) (y z : Y) : ∃ i, T i y = z := by
  by_contra! h
  have hs := ht y (fun u => if u = z then 1 else 0)
  simp [h] at hs
  exact (by positivity : (0:ℝ) < Fintype.card I).ne hs

omit [Fintype X] in
theorem distance_change (f : X → Y → Bool) (a b : X) {t : Y → Y}
    (ht : Function.Bijective t) :
    (mismatch (change t f a) (change t f b)).card ≤ 2 * (mismatch (f a) (f b)).card := by
  let e := Equiv.ofBijective t ht
  let A := mismatch (f a) (f b)
  have hs : mismatch (change t f a) (change t f b) ⊆ A ∪ A.image e.symm := by
    intro y hy
    by_cases h : f a y = f b y
    · refine mem_union_right _ (mem_image.mpr ⟨e y,mismatch_iff.mpr ?_,e.symm_apply_apply y⟩)
      intro he
      change f a (t y) = f b (t y) at he
      exact (mismatch_iff.mp hy) (by simp [change,h,he])
    exact mem_union_left _ (mismatch_iff.mpr h)
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (by rw [card_image_of_injective _ e.symm.injective,two_mul]))

end LogRank.Translates
