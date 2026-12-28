module
public import RollingFourier.UniformRetained
public import RollingFourier.ForbiddenPairs
public import TerminalTree.Main

@[expose] public section
namespace MultiplicationBudget.RollingFourier
open MeasureTheory Finset WeightedSinc OriginalOuter
open scoped BigOperators
noncomputable section
variable {A : Type} [Fintype A] [DecidableEq A]

/-- The actual uniform list abstraction in the previously verified
Packing endpoint uses natural pivot degrees. Casting to integers does
not change its atoms or finite convolution. -/
lemma packing_atom_cast {B : Type} [Fintype B] (x : B → ℕ) (a : ℕ) :
    Packing.atom x a = DiscreteFourier.atom (fun i => (x i:ℤ)) a := by
  unfold Packing.atom DiscreteFourier.atom
  apply Finset.expect_congr rfl
  intro i _
  simp

lemma packing_samples_cast {B : Type} (x : B → ℕ) (H : ℕ) (p : Fin H → B) :
    ((Packing.samples x H p : ℕ):ℤ) =
      DiscreteFourier.samples (fun i => (x i:ℤ)) H p := by
  unfold Packing.samples DiscreteFourier.samples
  push_cast
  rfl

/-- Supply the original real-law Fourier result directly to the
existing TerminalTree cap hypothesis, on the actual retained list. -/
theorem retained_packing_convolution (S : Finset A) (x : A → ℕ) (H a : ℕ) :
    Packing.atom (Packing.samples (fun i : S => x i.val) H) a ≤
      ∫ t in Set.Icc (0:ℝ) 1, ‖WeightedSinc.fourier (retainedWeight S) (fun i => (x i:ℤ)) t‖^H := by
  rw [packing_atom_cast]
  have heq : (fun p : Fin H → S => ((Packing.samples (fun i : S => x i.val) H p : ℕ):ℤ)) =
      DiscreteFourier.samples (fun i : S => (x i.val:ℤ)) H := by
    funext p
    exact packing_samples_cast (fun i : S => x i.val) H p
  rw [heq]
  exact retained_uniform_convolution S (fun i => (x i:ℤ)) H a

/-- The rolling low-mass estimate on every small actual pivot set gives
the light law required by TerminalTree. The integer embedding of a
natural finite pivot set preserves cardinality exactly. -/
theorem retained_terminal_light (S : Finset A) (_hp : 0 < S.card) (x : A → ℕ) (f : ℕ)
    (hsmall : ∀ U : Finset ℤ, U.card ≤ f →
      setMass (retainedWeight S) (fun i => (x i:ℤ)) U ≤ (1:ℝ)/8) :
    TerminalTree.light (fun i : S => x i.val) f := by
  classical
  intro L hL
  let U := L.image (fun n : ℕ => (n:ℤ))
  have hU : U.card ≤ f := card_image_le.trans hL
  have H := hsmall U hU
  have Heq : (𝔼 i : S, Pools.bit (x i.val ∈ L)) =
      setMass (retainedWeight S) (fun i => (x i:ℤ)) U := by
    unfold setMass retainedWeight
    rw [Fintype.expect_eq_sum_div_card]
    simp only [Fintype.card_coe]
    rw [div_eq_mul_inv, Finset.sum_mul,
      Finset.sum_coe_sort S (fun i => Pools.bit (x i ∈ L) * (S.card : ℝ)⁻¹)]
    rw [← Finset.sum_subset (Finset.subset_univ S) (fun i _ hi => by simp [hi])]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : x i ∈ L <;> simp [h, hi, U, Pools.bit_yes, Pools.bit_no, div_eq_mul_inv]
  rwa [Heq]

end
end MultiplicationBudget.RollingFourier
