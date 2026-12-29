module

public import LogRank.PeriodProtocol

/-! If a function and its translate have disjoint supports, one cannot approximate both by the same function. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {h c m L d b s e r : ℕ} {f : X → G → Bool} {A : Finset X} {B S : Finset G}
variable {H : AddSubgroup G} {x : G}
variable {U : Finset G}

theorem disjoint_squares (a : G) (p q : G → ℝ) (hq : ∀ x, q (x+a) = q x)
    (hd : ∀ x, p x ≠ 0 → p (x+a) = 0) :
    (∑ x, (p x)^2) ≤ 2 * ∑ x, (p x-q x)^2 := by
  let g (x : G) := (p x - q x)^2
  have he (x) : (p x)^2 + (p (x+a))^2 ≤ 2 * (g x + g (x+a)) := by
    have hu : p x * p (x+a) = 0 := by
      by_cases hx : p x = 0
      · rw [hx,zero_mul]
      rw [hd _ hx,mul_zero]
    unfold g
    rw [hq]
    nlinarith only [hu,sq_nonneg (p x + p (x+a) - 2*q x)]
  have ht := sum_le_sum (s := univ) (fun x _ => he x)
  have hs (f : G → ℝ) : ∑ x, f (x+a) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight a) f
  rw [sum_add_distrib,← Finset.mul_sum,sum_add_distrib,hs g,hs (fun x => (p x)^2)] at ht
  unfold g at ht
  linarith only [ht]

theorem fixed_average (hG : Spread.Binary G) (hx : x ∈ H) (P : G → Matrix Unit Unit ℝ)
    (y : G) : smooth (points H) P (y+x) () () = smooth (points H) P y () () := by
  have he := move_avg x (points H) (fun z => P (y+z) () ())
  rw [move_subgroup hG hx] at he
  simp only [smooth_entry,add_assoc]
  exact he.symm

def spreadMass (U : Finset G) (k : ℕ) (S : Finset G) (x : G) :=
  walk U k (fun y => Matrix.of (fun _ _ : Unit => if y ∈ S then (1:ℝ) else 0)) x () ()

theorem total_mass (hu : U.Nonempty) (S : Finset G) (k : ℕ) :
    ∑ x, spreadMass U k S x = (S.card:ℝ) := by
  induction k with
  | zero => simp [spreadMass,walk]
  | succ k ih =>
    have he (x) : spreadMass U (k+1) S x = avg U (fun u => spreadMass U k S (x+u)) :=
      smooth_entry _ _ _ _ _
    have hs (a) : (∑ x, spreadMass U k S (x+a)) = (S.card:ℝ) :=
      (Equiv.sum_comp (Equiv.addRight a) (spreadMass U k S)).trans ih
    simp only [he,← avg_sum,hs,avg_const hu]

end LogRank.Periods
