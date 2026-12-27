module

public import LogRank.CoupledFill

/-!
The same complementary cut works simultaneously at every order,
for independent seeds and after restriction to arbitrary subsets.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth
variable {X Y T : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {V C : Space X}

def Generates (R V : Space X) : Prop := R * V = V*V

omit [Fintype X] in
theorem Generates.restrict {R : Space X} (h : Generates R V) (m : T → X) :
    Generates (pull m R) (pull m V) := by
  unfold Generates
  rw [← pull_mul,← pull_mul,show R*V = V*V from h]

omit [Fintype X] in
theorem Generates.powers {R : Space X} (h : Generates R V)
    (S : Space X) (n : ℕ) :
    R^n * (V*S) = V^(n+1)*S := by
  rw [← mul_assoc,same_powers (show R*V = V*V from h),pow_succ]

omit [Fintype X] in
theorem Fills.generates (h : Fills V V C) (hc : C ≤ V) (hv : V ≤ V*V) :
    Generates (C ⊔ 1) V := by
  unfold Generates
  rw [Submodule.sup_mul,one_mul,sup_comm]
  exact le_antisymm (sup_le hv (prod_le hc le_rfl)) h

/-- Choosing the left side to minimize its dimension modulo
linear functions does not cost any extra right-hand generators.
The cut in this theorem is the annihilator of the very same C. -/
theorem paired_powers (f : X → Y → Bool) :
    let V := columns f
    let W := columns (Function.swap f)
    ∃ C, Least V V C ∧ dim C + dim (cut f C) = (bitMatrix f).rank ∧
      (∀ S : Space X, ∀ d : ℕ, (C ⊔ 1)^d * (V*S) = V^(d+1)*S) ∧
      (∀ T : Space Y, ∀ d : ℕ, cut f C ^d * (W*T) = W^(d+1)*T) := by
  obtain ⟨C,hc,hg,hd⟩ := coupled_fill f (le_refl _)
  exact ⟨C,hc,hd,(hc.2.1.generates hc.1 (columns_square f)).powers,
    Generates.powers hg⟩

end LogRank.Paired
