module

public import LogRank.ArcMarkFour

/-! Insert each marked pair into a homogeneous array, paying a fourth power per pair. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc.Taylor

open Finset Matrix Jet Compression
open scoped Classical
variable {I A : Type} [Fintype I] [Fintype A] {n s k d : ℕ}

theorem coat_next (X : Tape I (n+1) → (Option I → ℂ) → ℂ) :
    coat X = fun g => g none * ∑ i, g (some i) * coat (fun y => X (Match.cons i y)) g := by
  funext g
  rw [coat,cover_next,adjoin_light]
  simp only [coat,pow_succ',mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem coat_four (X : A → Tape I n → (Option I → ℂ) → ℂ)
    (hx : ∀ a y, Form s (X a y)) (hs : s+2*n ≤ k) (hk : k+k = d) :
    four d (fun a => coat (X a)) ≤
      (d:ℝ)^(4*n) * four d (fun p : A × Tape I n => X p.1 p.2) := by
  induction n generalizing A with
  | zero =>
    simp [coat,cover,mono,four,Fintype.sum_prod_type]
  | succ n ih =>
    let Y (p : A × I) (y : Tape I n) := X p.1 (Match.cons p.2 y)
    have hy (p : A × I) (y : Tape I n) : Form s (Y p y) := hx _ _
    have hf (a : A) (i : I) : Form (s+n+n) (coat (Y (a,i))) := by
      have h := (cover_bound (by omega : s+n ≤ d) (hy (a,i))).1
      exact (dark_bound (by omega : s+n+n ≤ d) h).1
    have he : (fun a => coat (X a)) =
        (fun a g => g none * ∑ i, g (some i) * coat (Y (a,i)) g) :=
      funext fun a => coat_next _
    rw [he]
    apply (put_four (X := fun a i => coat (Y (a,i))) hf (by omega) hk).trans
    apply (mul_le_mul_of_nonneg_left (ih Y hy (by omega)) (by positivity : (0:ℝ) ≤ d^4)).trans_eq
    rw [← mul_assoc,← pow_add,show 4+4*n = 4*(n+1) by omega]
    simp only [four,Y,Fintype.sum_prod_type,Match.sum_cons]

end LogRank.Square.Fast.Arc.Taylor
