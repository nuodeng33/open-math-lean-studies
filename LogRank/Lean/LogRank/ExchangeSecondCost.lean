module

public import LogRank.ExchangeOff

/-! Rotated estimates before and after summation over insertion sites. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Exchange

open Finset Matrix Moment Compression
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

variable {B : Type} [DecidableEq A] [DecidableEq B] [Fintype B]
  {C : A → J → Matrix I O ℝ} {c : A → ℝ}

variable {p : Inputs A B J O → ℝ}


theorem energy_split (q : J × V → ℝ) : en q = ∑ i, en (atSlot q i) :=
  middle _ _

theorem twice_cost (h : ∀ a, Bounds (C a) (c a)) (a : A)
    (q : (J × (B → J)) × (I × Rest a O) → ℝ)
    (r : TwiceIndex A B J O → ℝ)
    (hr : ∀ k u, atSlot (atSlot r k) u = (slot a (C a k))ᵀ *ᵥ atSlot q u) :
    en r ≤ c a^2 * en q := by
  rw [energy_split,energy_split q]
  simp only [energy_split (atSlot r _),hr]
  rw [sum_comm,Finset.mul_sum]
  exact sum_le_sum fun u _ => ((h a).slot a).rotated _

theorem before_cost (h : ∀ a, Bounds (C a) (c a)) (a : A) :
    en (before C p a) ≤ c a^2 * en p :=
  (twice_cost h a (emit C p a) (before C p a) (twice_trans C p a)).trans
    (mul_le_mul_of_nonneg_left (emit_norm h p a) (sq_nonneg _))

omit [Fintype J] in
theorem after_slot (C : A → J → Matrix I O ℝ) (p : Inputs A B J O → ℝ)
    (a : A) (k : J) (u : J × (B → J)) :
    atSlot (atSlot (after C p a) k) u =
      (slot a (C a k))ᵀ *ᵥ atSlot (insertAll (emit C p a)) u := by
  have hs {U : Type} (q : (J × (B → J)) × U → ℝ) :
      atSlot (insertAll q) u = ∑ b, atSlot q (move b u) := by
    funext v
    simp only [atSlot,insertAll,Finset.sum_apply,pull_apply]
  change atSlot (insertAll (twiceAt C p a k)) u = _
  rw [hs,hs]
  funext v
  simp only [twice_trans,Finset.sum_apply,mulVec,dotProduct_sum]

theorem after_cost (h : ∀ a, Bounds (C a) (c a)) (a : A) :
    en (after C p a) ≤ c a^2 * en (insertAll (emit C p a)) :=
  twice_cost h a _ _ (after_slot C p a)

omit [DecidableEq A] in
theorem aggregate {v : A → V → ℝ} {e : A → ℝ}
    (hn : ∀ a, 0 ≤ c a) (he : ∀ a, 0 ≤ e a)
    (h : ∀ a, en (v a) ≤ c a^2 * e a) :
    en (∑ a, v a) ≤ (∑ a, (c a)^2) * ∑ a, e a := by
  have aux : en (∑ a, v a) ≤ (∑ a, c a * Real.sqrt (e a))^2 := by
    rw [en,sum_dotProduct,sq,Finset.sum_mul_sum]
    refine sum_le_sum fun a _ => ?_
    rw [dotProduct_sum]
    refine sum_le_sum fun d _ => ?_
    have ha := hn a
    have hd := hn d
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt (he a),Real.sq_sqrt (he d)]
    exact (Angle.cs _ _).trans (mul_le_mul (h a) (h d) (en_nn _) ((en_nn _).trans (h a)))
  have hh := Angle.cs c (fun a => Real.sqrt (e a))
  simp only [dotProduct,← sq,Real.sq_sqrt (he _)] at hh
  exact aux.trans hh

end LogRank.Exchange
