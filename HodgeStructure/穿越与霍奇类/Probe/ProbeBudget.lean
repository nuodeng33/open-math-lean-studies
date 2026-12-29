import ProbeLocal
import Mathlib.Tactic.IntervalCases

noncomputable section
namespace ThreeTests
open Matrix Set
open scoped Matrix.Norms.Elementwise
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open StructureCompetition

omit [DecidableEq ι] in
theorem blindScale {A X : Sq ι} (r : ℝ) (h : blind A X) : blind A (r • X) := by
  intro i j
  rw [mul_smul_comm,Matrix.smul_apply,Matrix.smul_apply,h i j]

omit [DecidableEq ι] in
theorem unitFailure [LinearOrder ι] (A B : Sq ι) (a : ι) :
    ∃ X : Sq ι, ‖X‖ = 1 ∧ blind A X ∧ blind B X := by
  obtain ⟨X,hx,h1,h2⟩ := pairFails A B a
  exact ⟨‖X‖⁻¹ • X,norm_smul_inv_norm hx,blindScale _ h1,blindScale _ h2⟩

theorem exactFixed [LinearOrder ι] {a b c : ι} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (w : ι → ℕ) (hw : Function.Injective w) :
    (∀ A B : Sq ι, ∃ X : Sq ι, ‖X‖ = 1 ∧ blind A X ∧ blind B X) ∧
    (1:Sq ι).PosDef ∧ (second w).PosDef ∧ (third a b).PosDef ∧
    (∀ X : Sq ι, blind 1 X → blind (second w) X → blind (third a b) X → X = 0) :=
  ⟨fun A B => unitFailure A B a, PosDef.one,secondPositive w,thirdPositive a b,
    triple hab hca hcb w hw⟩

theorem together {a b c : ι} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (w : ι → ℕ) (hw : Function.Injective w)
    {K : Set (Sq ι)} (hK : IsCompact K) (hne : K.Nonempty) (h0 : 0 ∉ K) :
    W_M output K 1 = 0 ∧ W_R (output ∘ universalProj output) K 1 = 0 ∧
    W_M (output ∘ universalProj output) K 1 = 0 ∧
    ExactLocal output K 3 ∧ ExactLocal (output ∘ universalProj output) K 3 := by
  obtain ⟨hz,hR,hM,hpres⟩ := samePresentation hab hca hcb w hw hK hne h0 le_rfl
  have hs := threeLocal hab hca hcb w hw h0
  exact ⟨hz,hR,hM,hs,(hpres 3).mpr hs⟩

theorem equalPowers (k : ℕ) (hk : k ≤ 3) :
    2^k+3^k+10^k+11^k = (1:ℕ)^k+5^k+8^k+12^k := by
  interval_cases k <;> decide

end ThreeTests
