module

public import LogRank.GramGenerate

/-!
Unconditional costs from a Gram representation with a real
low-rank correction, or from one-sided quadratic generation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BinaryGrowth

open ProductGrowth Paired Matrix Masking
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I]
    {f : X → Y → Bool} {g : X → X → Bool} {P : Space X}
    {L : Matrix X X ℝ} {a : I → X → ℝ}

theorem gram_count (h : bitMatrix g - L = gram a ∨ L - bitMatrix g = gram a) :
    Fintype.card (Set.range g) ≤
      (2^(1+L.rank)*(1+(bitMatrix g).rank+L.rank))^2 := by
  have hs : dim (1 ⊔ (columns g ⊔ space L)) ≤ 1+(bitMatrix g).rank+L.rank := by
    rw [add_assoc]
    exact (dim_sup _ _).trans (Nat.add_le_add dim_one ((dim_sup _ _).trans
      (Nat.add_le_add (dim_columns _).le (space_rank _).le)))
  have ht := count (f := g) le_sup_left (le_sup_left.trans le_sup_right) (gram_fills h)
  rw [space_rank] at ht
  exact ht.trans (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hs) _)

theorem gram_bits (h : bitMatrix g - L = gram a ∨ L - bitMatrix g = gram a) :
    Computes g (2*(1+L.rank+height (1+(bitMatrix g).rank+L.rank))+1) := by
  apply computes_row_count
  apply (gram_count h).trans
  rw [Nat.mul_comm 2,pow_mul,pow_add (2:ℕ) (1+_) (height _)]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (lt_two_height _).le) _

omit [Fintype X] [Fintype Y] in
theorem unital_fills (h : Fills (columns f) (columns f) P) :
    (1 ⊔ columns f)*(1 ⊔ columns f) ≤ (1 ⊔ P)*(1 ⊔ columns f) := by
  let V := 1 ⊔ columns f
  have hh : V ≤ (1 ⊔ P)*V := (one_mul V).ge.trans (prod_le le_sup_left le_rfl)
  have hp : columns f * columns f ≤ (1 ⊔ P)*V :=
    h.trans (sup_le (le_sup_right.trans hh) (prod_le le_sup_right le_sup_right))
  rw [Submodule.sup_mul,one_mul,Submodule.mul_sup,mul_one]
  exact sup_le hh (sup_le (le_sup_right.trans hh) hp)

theorem generated_bits (h : Fills (columns f) (columns f) P) :
    Computes f (2*(1+dim P+height (1+(bitMatrix f).rank))+1) := by
  have hm := bits (f := f) le_sup_left le_sup_right (unital_fills h)
  have hd : dim (1 ⊔ columns f) ≤ 1+(bitMatrix f).rank :=
    (dim_sup _ _).trans (Nat.add_le_add dim_one (dim_columns _).le)
  exact hm.weaken (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (height_mono hd) _)) _)

end LogRank.BinaryGrowth
