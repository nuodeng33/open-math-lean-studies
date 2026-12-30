module

public import LogRank.ArcSpace

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Equiv Finset Matrix Jet Compression
open scoped Classical ComplexConjugate

variable {A I : Type} [Fintype A] [Fintype I] {s k d : ℕ}

theorem dummy_four {X : A → (Option I → ℂ) → ℂ} (hx : ∀ a, Form s (X a))
    (hs : s+1 ≤ k) (hk : k+k = d) :
    four d (fun a g => g none * X a g) ≤ (d:ℝ)^2 * four d X := by
  rw [four,four,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun b _ => ?_
  have he : (fun g => g none * X a g * (g none * X b g)) =
      (fun g => g none ^ 2 * (X a g * X b g)) := by funext g; ring
  rw [he]
  exact (dark_bound (by omega : s+s+2 ≤ d) ((hx a).mul (hx b))).2

theorem put_pair {T U : I → (Option I → ℂ) → ℂ} (ht : ∀ i, Form s (T i))
    (hu : ∀ i, Form s (U i)) (hs : s+2 ≤ k) (hk : k+k = d) :
    sqMean d (fun g => (g none * ∑ i, g (some i) * T i g) *
      (g none * ∑ j, g (some j) * U j g)) ≤
      (d:ℝ)^4 * ∑ i, ∑ j, sqMean d (fun g => T i g * U j g) := by
  let X (t : Tape I 2) (g : Option I → ℂ) := T (t 0) g * U (Match.tail t 0) g
  have hx (t : Tape I 2) : Form (s+s) (X t) := (ht _).mul (hu _)
  have he : (fun g => (g none * ∑ i, g (some i) * T i g) *
      (g none * ∑ j, g (some j) * U j g)) = coat X := by
    funext g
    rw [coat,cover,csum_cons]
    simp only [csum_cons,mono_cons,X,Match.cons_zero,Match.tail_cons,Fintype.sum_unique,
      show mono (default : Tape I 0) (light g) = 1 by simp [mono]]
    rw [mul_mul_mul_comm, sum_mul_sum]
    simp only [light,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he]
  have hh := coat_bound (by omega : s+s+2+2 ≤ d) hx
  simpa only [vsq,Match.sum_cons,X,Match.cons_zero,Match.tail_cons,Fintype.sum_unique]
    using hh

theorem put_four {X : A → I → (Option I → ℂ) → ℂ} (hx : ∀ a i, Form s (X a i))
    (hs : s+2 ≤ k) (hk : k+k = d) :
    four d (fun a g => g none * ∑ i, g (some i) * X a i g) ≤
      (d:ℝ)^4 * four d (fun p : A × I => X p.1 p.2) := by
  rw [four,four,Fintype.sum_prod_type,mul_sum]
  refine sum_le_sum fun a _ => ?_
  simp only [Fintype.sum_prod_type]
  conv_rhs => rw [sum_comm,mul_sum]
  exact sum_le_sum fun b _ => put_pair (hx a) (hx b) hs hk

end LogRank.Square.Fast.Arc
