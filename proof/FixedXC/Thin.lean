module

public import FixedXC.AnchorRatio
import Mathlib.Data.Fintype.Pi

/-!
A finite extraction of rapidly separated homogeneous coordinates.

We colour ordered minors by sign, and colour tuples with two extra
elements by cross-ratio comparisons. No general-position assumption is
needed. Degenerate tuples lead to the vanishing-minor alternative.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC

namespace Thinning

variable {r m : ℕ}

def signPair (x : ℝ) : Bool × Bool := (decide (x < 0), decide (0 < x))

private theorem trichotomy (x y : ℝ) (h : signPair x = signPair y) :
    (x < 0 ↔ y < 0) ∧ (0 < x ↔ 0 < y) := by
  simpa only [signPair, Prod.mk.injEq, decide_eq_decide] using h

theorem orientation (P : Wide r m → Row r)
    (h : ∀ e f : Fin r ↪o Wide r m,
      signPair (Matrix.of (P ∘ e)).det = signPair (Matrix.of (P ∘ f)).det) :
    (∀ f : Fin r ↪o Wide r m, (Matrix.of (P ∘ f)).det = 0) ∨
    ∃ σ : ℝ, σ ≠ 0 ∧ Oriented P σ := by
  let e := Fin.castLEOrderEmb (show r ≤ r + m + 2*r by omega)
  rcases lt_trichotomy (Matrix.of (P ∘ e)).det 0 with hneg | hz | hpos
  · refine Or.inr ⟨-1, neg_ne_zero.mpr one_ne_zero, fun f ↦ ?_⟩
    rw [neg_one_mul, neg_pos]
    exact (trichotomy _ _ (h e f)).1.mp hneg
  · refine Or.inl (fun f ↦ ?_)
    obtain ⟨hn, hp⟩ := trichotomy _ _ (h e f)
    rw [hz] at hn hp
    exact le_antisymm (not_lt.mp (fun h ↦ lt_irrefl _ (hp.mpr h)))
      (not_lt.mp (fun h ↦ lt_irrefl _ (hn.mpr h)))
  · refine Or.inr ⟨1, one_ne_zero, fun f ↦ ?_⟩
    rw [one_mul]
    exact (trichotomy _ _ (h e f)).2.mp hpos

end Thinning

open Thinning

/-- The number of input rows sufficient to force a sample of size m.
A single Ramsey selection uses arity r+2 and at most two sign bits plus
one comparison bit per ordered pair of slots. -/
def thinBound (r m : ℕ) : ℕ :=
  Ramsey.bound (r+m+2*r+2) (4 * 2^(r*r)) (r+2)

/-- The quantitative extraction applies also in ranks zero and one. -/
theorem thin_explicit (r m n : ℕ) (hn : thinBound r m ≤ n) (P : Fin n → Fin r → ℝ) :
      ∃ e : Fin m ↪o Fin n,
        ((∀ f : Fin r ↪o Fin m, (Matrix.of (fun i j ↦ P (e (f i)) j)).det = 0) ∨
          ∃ A : Fin m → Fin r → ℝ, Rapid 2 A ∧
            ∀ w : Fin r → ℝ, ∃ c : Fin r → ℝ, ∀ i,
              (∑ j, P (e i) j * w j) = ∑ j, A i j * c j) := by
  have hcard : Fintype.card ((Bool × Bool) × (Fin r → Fin r → Bool)) = 4 * 2^(r*r) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, Fintype.card_fin,
      pow_mul]
  have hN : Ramsey.bound (r+m+2*r+2)
      (Fintype.card ((Bool × Bool) × (Fin r → Fin r → Bool))) (r+2) ≤ n := by
    rw [hcard]
    exact hn
  obtain ⟨v, hv, hu⟩ := Ramsey.joint hN
    (fun t ↦ signPair (Matrix.of (P ∘ t)).det)
    (fun t ↦ colour (P ∘ t))
  let B := P ∘ v
  have hs : Stable B := hu
  refine ⟨(middle r).trans v, ?_⟩
  rcases orientation B hv with hz | ⟨σ, hσ, ho⟩
  · exact Or.inl (fun f ↦ hz (f.trans (middle r)))
  · exact Or.inr ⟨scaled B σ, rapid_scaled hσ ho hs, span_scaled hσ ho⟩

/-- A sufficiently long list of rows contains an ordered sublist of the
requested size on which either every maximal minor vanishes, or a change
of basis gives positive coordinates whose ratios at least double at each
step. The same change of basis works for all linear tests. -/
theorem thin {r : ℕ} (_hr : 2 ≤ r) (m : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ P : Fin n → Fin r → ℝ,
      ∃ e : Fin m ↪o Fin n,
        ((∀ f : Fin r ↪o Fin m, (Matrix.of (fun i j ↦ P (e (f i)) j)).det = 0) ∨
          ∃ A : Fin m → Fin r → ℝ, Rapid 2 A ∧
            ∀ w : Fin r → ℝ, ∃ c : Fin r → ℝ, ∀ i,
              (∑ j, P (e i) j * w j) = ∑ j, A i j * c j) := by
  exact ⟨thinBound r m, thin_explicit r m⟩

end FixedXC
