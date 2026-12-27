module

public import LogRank.BinaryRates

/-!
For V² contained in (1+P)V+E, each direction of P costs
one leading bit and a direction of E costs only a fraction
of a bit. No column is required to be one of the generators.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weighted

open BinaryGrowth ProductGrowth

variable {X Y : Type} [Fintype X] [Fintype Y] {V P E : Space X} {z : ℝ} {b q : ℕ}
    {f : X → Y → Bool}

theorem profiles (h₁ : 1 ≤ V) (hc : columns f ≤ V) (he : V*V ≤ (1 ⊔ P)*V ⊔ E)
    (hz : 0 ≤ z) (ht : z < 1) (hd : 2 ≤ (1+z)^(2*b)) :
    (Fintype.card (Set.range f):ℝ) ≤
      (rate z^(dim P+1) * rate (z^2)^(dim E+1) * dim V)^(2*b) := by
  classical
  let l (x : Set.range f) := x.property.choose
  have hl (x) : f (l x) = x.val := x.property.choose_spec
  let k := Fintype.card (Set.range f)
  have hs : ∀ i, series (pull l V) i ≤ cost P E V i := by
    intro i
    unfold series cost
    rw [← pull_pow]
    exact (dim_pull _ _).trans (ProductGrowth.mono (mixed_powers le_sup_left he h₁ i))
  have hu := Weighted.lower hz hd k (representatives h₁ hc _ hl)
    ((pull_one _).ge.trans (pull_le h₁)) (Nat.le_succ _)
  rw [mul_assoc]
  exact hu.trans (pow_le_pow_left₀ (nonneg hz _ _)
    ((Weighted.mono hz hs k).trans (bound P E V hz ht k)) _)

def costBits (m b q R : ℕ) := m+1+q+height R*(2*b)

theorem profile_bound (h₁ : 1 ≤ V) (hc : columns f ≤ V) (he : V*V ≤ (1 ⊔ P)*V ⊔ E)
    (hb : 0 < b) (h : (dim P+1)+(dim E+1) ≤ b*q) :
    Fintype.card (Set.range f) ≤ 2^(costBits (dim P) b q (dim V)) := by
  obtain ⟨z,hz,ht,heq,hq⟩ := tuning hb
  have hx := profiles h₁ hc he hz ht heq.ge
  rw [mul_pow] at hx
  have hy := hx.trans (mul_le_mul_of_nonneg_right (pay hz ht heq hq h) (by positivity))
  have ha : (Fintype.card (Set.range f):ℝ) ≤
      (2:ℝ)^(dim P+1+q)*((2:ℝ)^height (dim V))^(2*b) := by
    apply hy.trans
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (lt_two_height (dim V)).le) _) (by positivity)
  unfold costBits
  rw [pow_add 2 (dim P+1+q),pow_mul]
  exact_mod_cast ha

theorem protocol (h₁ : 1 ≤ V) (hc : columns f ≤ V) (he : V*V ≤ (1 ⊔ P)*V ⊔ E)
    (hb : 0 < b) (h : (dim P+1)+(dim E+1) ≤ b*q) :
    Computes f (costBits (dim P) b q (dim V)+1) :=
  computes_row_count f (profile_bound h₁ hc he hb h)

end LogRank.Weighted
