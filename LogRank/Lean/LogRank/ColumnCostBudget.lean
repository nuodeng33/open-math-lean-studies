module

public import LogRank.ColumnCostRows

/-! Use only the arithmetic mean of the response ranks over the columns. No condition on the span of different blocks is imposed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.ColumnCost

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth StatePick
variable {ε : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {f : X → Y → Bool} {a p j u : ℕ}

open Abundant

def Portfolio (f : X → Y → Bool) (q k d : ℕ) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (z : Matrix X Z ℝ) (W : Y → Matrix X Z ℝ) (G : X → Finset Y),
    (∀ x, z x ⬝ᵥ z x ≤ 1) ∧ Certifies f z W G k ∧
    Fintype.card X * Fintype.card Y ≤ 2^q * ∑ x, (G x).card ∧
    (∑ y, (W y * zᵀ).rank) ≤ Fintype.card Y * 2^d

def width (q k d n : ℕ) := height k+8+q+n+d
def spend (q k d n : ℕ) := q+1 + 128*(1+(n+1))*k*(width q k d n+1)

theorem bill (k q n d : ℕ) : 16*k*scale (q+1) n * 2^d ≤ 2^width q k d n := by
  have hh := Nat.mul_le_mul_right (2^d)
    (Nat.mul_le_mul_right (scale (q+1) n) (Nat.mul_le_mul_left 16 (lt_two_height k).le))
  apply hh.trans_eq
  simp only [scale,width,pow_add]
  ring

theorem excludes [Nonempty X] [Nonempty Y] (hb : Balanced (Function.swap f) (2^p) a)
    (hk : 0 < k) (hq : q+3 ≤ n) (ha : a ≤ 2^n)
    (hs : spend q k d n ≤ p) : ¬ Portfolio f q k d := by
  rintro ⟨Z,_,z,W,G,hz,hl,hg,hr⟩
  obtain ⟨A,hA,h⟩ := book hl
  obtain ⟨S,hc,hp⟩ := rows_of_density hg
  have hv : q+1 ≤ p := (Nat.le_add_right _ _).trans hs
  apply obstruction hb hA hk hz hc hp hq ha hv hs
  have hh : ∑ y, mass (A y) ≤ Fintype.card Y * (2:ℝ)^d := by
    apply le_trans (sum_le_sum fun i _ => h i)
    exact_mod_cast hr
  apply le_trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [← mul_assoc,mul_comm _ (Fintype.card Y:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast bill k q n d) (by positivity)

end LogRank.ColumnCost
