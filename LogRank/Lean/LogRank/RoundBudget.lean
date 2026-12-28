module

public import LogRank.NormalizeValues

/-! Uniform numerical conditions for one entire round at fixed degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


def Controls (b k : ℕ) : Prop :=
  2 ≤ b ∧ 2*k+2*k+1 ≤ b ∧ 2^(4*k) ≤ b ∧
    factorSize (2*k) ≤ b ∧ ceilingCost (2*k) ≤ b

def Budget (b k c : ℕ) : Prop := Controls b k ∧ ready (2*k) (2*k) c b

theorem eventually_exceeds (u : ℝ) : ∀ᶠ b : ℕ in atTop, u ≤ b := by
  obtain ⟨n,hn⟩ := exists_nat_gt u
  filter_upwards [eventually_ge_atTop n] with b hb
  exact hn.le.trans (by exact_mod_cast hb)

theorem eventually_budget (k c : ℕ) : ∀ᶠ b in atTop, Budget b k c := by
  filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop (2*k+2*k+1),
    eventually_ge_atTop (2^(4*k)),eventually_exceeds (factorSize (2*k)),
    eventually_exceeds (ceilingCost (2*k)),eventually_ready (2*k) (2*k) c]
    with b hb hk hw hf he hr
  exact ⟨⟨hb,hk,hw,hf,he⟩,hr⟩

variable {g : X → Y → Bool}

def encodes (g : X → Y → Bool) (z : X → Z → ℝ) (T : X → Finset Y)
    (b m k c : ℕ) : Prop :=
  Fintype.card Z ≤ b^c ∧ (∀ x, (T x).Nonempty) ∧ (∀ x, Radius b k (en (z x))) ∧
  ∀ x, ∀ y ∈ T x, Represents g z b m k x y

end LogRank.Rounds
