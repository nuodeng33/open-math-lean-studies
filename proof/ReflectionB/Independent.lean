module

public import OrderedB.OddDegree

/-! Independent outputs force all 33 ordered parameters to be independent, without any condition on guards. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial Algebra Set
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {R : Type} [CommRing R] [Algebra ℚ R]

lemma in_subalgebra {ι : Type} (w : ι → R) (i : ι) :
    w i ∈ Algebra.adjoin ℚ (range w) :=
  Algebra.subset_adjoin (mem_range_self i)

def liftCoords {ι : Type} (w : ι → R) (i : ι) :
    Algebra.adjoin ℚ (range w) := ⟨w i,in_subalgebra w i⟩

lemma generated_top {ι : Type} (w : ι → R) :
    Algebra.adjoin ℚ (range (liftCoords w)) = ⊤ := by
  let S := Algebra.adjoin ℚ (range w)
  let A := Algebra.adjoin ℚ (range (liftCoords w))
  refine top_unique ?_
  intro y hy
  clear hy
  obtain ⟨x,hx⟩ := y
  change (⟨x,hx⟩ : S) ∈ A
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨i,rfl⟩ := h
    exact in_subalgebra (liftCoords w) i
  | algebraMap r => exact A.algebraMap_mem r
  | add _ _ _ _ ha hb => exact A.add_mem ha hb
  | mul _ _ _ _ ha hb => exact A.mul_mem ha hb

theorem raw_independent [IsDomain R] [FaithfulSMul ℚ R] (w : Slots R)
    (h : AlgebraicIndependent ℚ (vec (raw w))) : AlgebraicIndependent ℚ w := by
  let S := Algebra.adjoin ℚ (range w)
  have hy : AlgebraicIndependent ℚ (vec (raw (liftCoords w))) := by
    apply AlgebraicIndependent.of_comp S.val
    change AlgebraicIndependent ℚ (S.val.toRingHom ∘ vec (raw (liftCoords w)))
    rw [map_vec]
    exact h
  have halg : Algebra.IsAlgebraic (Algebra.adjoin ℚ (range (liftCoords w))) S := by
    rw [Algebra.isAlgebraic_def]
    intro x
    have hx : x ∈ Algebra.adjoin ℚ (range (liftCoords w)) := by
      rw [generated_top];trivial
    exact isAlgebraic_algebraMap (A := S) (⟨x,hx⟩ : Algebra.adjoin ℚ (range (liftCoords w)))
  have hx := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite ℚ
    (liftCoords w) hy.cardinalMk_le_trdeg
  exact hx.1.map (f := S.val) Subtype.val_injective.injOn

end
end MultiplicationBudget.ReflectionB
