import IsoMukaiCocycle
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination

/-! Topological untwisting of a projective bundle with a rational Čech
lift. The additive cochain is constructed from a partition of unity. -/
noncomputable section

namespace IsoMukai

open Set

variable {X ι : Type*} [TopologicalSpace X] {U : Cover X ι}

structure BField (U : Cover X ι) where
  b : ι → ι → ι → ℚ
  repeatLast : ∀ i j, b i j j = 0
  repeatEnds : ∀ i j, b i j i = 0
  swap : ∀ i j k, b i j k = -b i k j
  reverse : ∀ i j k, b i j k = -b k j i
  closed : ∀ i j k l, ∀ x ∈ U.U i ∩ U.U j ∩ U.U k ∩ U.U l,
    b i j k + b i k l = b j k l + b i j l

namespace BField

def phase (a : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * a)

theorem phase_zero : phase 0 = 1 := by simp [phase]

theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp only [phase, Complex.ofReal_add, mul_add, Complex.exp_add]

theorem phase_cont : Continuous phase := by
  exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

variable (β : BField U)

def alpha : Multiplier U ℂ where
  value i j k _ := phase (β.b i j k)
  cont _ _ _ := continuousOn_const
  normal i j _ _ := by rw [β.repeatEnds, Rat.cast_zero, phase_zero]
  reverse i j k _ _ := by
    rw [← phase_add, β.reverse i j k, Rat.cast_neg, neg_add_cancel, phase_zero]
  cocycle i j k l x hx := by
    rw [← phase_add, ← phase_add, ← Rat.cast_add, ← Rat.cast_add, β.closed i j k l x hx]

variable [Fintype ι] (ρ : PartitionOfUnity ι X)

def cochain (i j : ι) (x : X) : ℝ := ∑ k, ρ k x * β.b k i j

theorem cochain_cont (i j : ι) : Continuous (β.cochain ρ i j) := by
  exact continuous_finsetSum _ fun k _ => (ρ k).continuous.mul continuous_const

theorem boundary (hρ : ρ.IsSubordinate U.U) (i j k : ι)
    {x : X} (hx : x ∈ U.U i ∩ U.U j ∩ U.U k) :
    β.cochain ρ i j x + β.cochain ρ j k x = β.b i j k + β.cochain ρ i k x := by
  have hone : ∑ l, ρ l x = 1 :=
    ρ.sum_finsupport' (mem_univ x) (Finset.subset_univ _)
  have hz : ((β.b i j k : ℚ) : ℝ) =
      ∑ l, ρ l x * (β.b i j k : ℝ) := by rw [← Finset.sum_mul, hone, one_mul]
  rw [hz, cochain, cochain, cochain, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : ρ l x = 0
  · simp [h]
  have hl : x ∈ U.U l := hρ l (subset_closure (show x ∈ Function.support (ρ l) from h))
  rw [← mul_add, ← mul_add, ← Rat.cast_add, ← Rat.cast_add,
    β.closed l i j k x ⟨⟨⟨hl,hx.1.1⟩,hx.1.2⟩, hx.2⟩]

def weight (i j : ι) (x : X) := phase (-β.cochain ρ i j x)

theorem weight_cont (i j : ι) : Continuous (β.weight ρ i j) :=
  phase_cont.comp (β.cochain_cont ρ i j).neg

theorem weight_self (i : ι) (x : X) : β.weight ρ i i x = 1 := by
  simp [weight, cochain, β.repeatLast, phase_zero]

theorem weight_reverse (i j : ι) (x : X) : β.weight ρ i j x * β.weight ρ j i x = 1 := by
  have h : β.cochain ρ i j x = -β.cochain ρ j i x := by
    simp only [cochain, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun l _ => by rw [β.swap l i j, Rat.cast_neg, mul_neg]
  rw [weight, weight, ← phase_add, h, neg_neg, add_neg_cancel, phase_zero]

theorem weight_comp (hρ : ρ.IsSubordinate U.U) (i j k : ι)
    {x : X} (hx : x ∈ U.U i ∩ U.U j ∩ U.U k) :
    β.weight ρ j k x * β.weight ρ i j x * β.alpha.value i j k x = β.weight ρ i k x := by
  simp only [alpha, weight, ← phase_add]
  congr 1
  linear_combination -β.boundary ρ hρ i j k hx

variable {E D : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup D] [NormedSpace ℂ D]

def ordinary (hρ : ρ.IsSubordinate U.U) (P : Twisted β.alpha E) :
    VectorBundleCore ℂ X E ι where
  baseSet := U.U
  isOpen_baseSet := U.isOpen
  indexAt := U.indexAt
  mem_baseSet_at := U.mem
  coordChange i j x := β.weight ρ i j x • P.T i j x
  coordChange_self i x hx v := by rw [β.weight_self, one_smul, P.self i x hx]
  continuousOn_coordChange i j := (β.weight_cont ρ i j).continuousOn.smul (P.cont i j)
  coordChange_comp i j k x hx v := by
    change β.weight ρ j k x • P.T j k x (β.weight ρ i j x • P.T i j x v) =
      β.weight ρ i k x • P.T i k x v
    rw [map_smul, P.comp i j k x hx, smul_smul, smul_smul, β.weight_comp ρ hρ i j k hx]

/-- The untwisted transitions give exactly the same Hom gluing data as
the original projective transitions. -/
theorem hom_ordinary (hρ : ρ.IsSubordinate U.U)
    (P : Twisted β.alpha E) (Q : Twisted β.alpha D)
    (i j : ι) (x : X) (f : D →L[ℂ] E) (v : D) :
    (β.ordinary ρ hρ P).coordChange i j x
      (f ((β.ordinary ρ hρ Q).coordChange j i x v)) = P.homChange Q i j x f v := by
  change β.weight ρ i j x • P.T i j x (f (β.weight ρ j i x • Q.T j i x v)) = _
  rw [map_smul, map_smul, smul_smul, β.weight_reverse, one_smul, Twisted.homChange_apply]

theorem exists_ordinary [NormalSpace X] [ParacompactSpace X] (P : Twisted β.alpha E) :
    ∃ (ρ : PartitionOfUnity ι X) (hρ : ρ.IsSubordinate U.U),
      VectorBundle ℂ E (β.ordinary ρ hρ P).Fiber := by
  obtain ⟨η, hη⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U.U U.isOpen
    (fun x _ => Set.mem_iUnion.mpr ⟨U.indexAt x, U.mem x⟩)
  exact ⟨η, hη, (β.ordinary η hη P).vectorBundle⟩

end BField

end IsoMukai
