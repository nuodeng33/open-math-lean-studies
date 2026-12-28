module

public import Chapter10ShapePolynomial
public import StructureCompetition.Physical45.FiveSwap

/-! The selected direction is the fifth cubic coefficient. In the
39-coordinate output this is the single slot with index 15. -/
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open Marks45 Transition45
noncomputable section

open RawPolynomial Matrix

def ray : Cubic := Pi.single 4 1

theorem ray_last : ray 9 = 0 := by simp [ray]

theorem ray_nil : nil ray = Pi.single (15 : Fin 39) 1 := by
  funext i
  fin_cases i <;> norm_num [nil, ray, slot, Pi.single_apply]

def pairTest (a b c : K) (s : Fin 4 → K) : Prop :=
  ∃ u : Fin 39 → K, (Jmod a b c).mulVec u = Pi.single 15 1 ∧
    ∀ i, (c-b) * (shapeMod a b c i ⬝ᵥ u) = s i

theorem certify_pair {a b c : K} {A B : Matrix (Fin 39) (Fin 39) K}
    (h : Jmod a b c = A) (hinv : A * B = 1)
    (L R : Fin 39 → ℕ → Dual)
    (hg : ∀ i j, shapeMod a b c i j = tableShape b c L R i j)
    (s : Fin 4 → K)
    (hs : ∀ i, (c-b) * (tableShape b c L R i ⬝ᵥ fun j => B j 15) = s i) :
    pairTest a b c s := by
  refine ⟨fun j => B j 15, ?_, ?_⟩
  · funext i
    rw [h]
    change (A * B) i 15 = _
    rw [hinv]
    simp [Matrix.one_apply, Pi.single_apply]
  · intro i
    rw [funext (hg i)]
    exact hs i

private theorem swap_shape (a b c : K) (i : Fin 4) :
    shapeMod a c b i = -(shapeMod a b c i ∘ swappedEquiv) := by
  funext j
  change shapeMod a c b i j = -shapeMod a b c i (swappedColumn j)
  rw [← shape_dual, ← shape_dual, swapped_input]
  have hr : shapeValue (seed (residueInputs a b c 0) (switchInput (colInput j))) i =
      -shapeValue (seed (residueInputs a c b 0) (colInput j)) i := by
    unfold shapeValue
    simp_rw [switched_seed]
    simp only [switchInput]
    ring
  rw [hr, TrivSqZeroExt.snd_neg, neg_neg]

private theorem swap_dot (f g : Fin 39 → K) :
    (f ∘ swappedEquiv) ⬝ᵥ (g ∘ swappedEquiv) = f ⬝ᵥ g :=
  Equiv.sum_comp swappedEquiv (fun j => f j * g j)

theorem pairTest.swap {a b c : K} {s : Fin 4 → K} (h : pairTest a b c s) :
    pairTest a c b s := by
  obtain ⟨u,jacEq,shapeEq⟩ := h
  refine ⟨u ∘ swappedEquiv, ?_, ?_⟩
  · rw [swapped_jacobian a c b, ← jacEq]
    funext i
    exact swap_dot (Jmod a b c i) u
  · intro i
    rw [swap_shape, neg_dotProduct, swap_dot, ← neg_sub c b, neg_mul_neg]
    exact shapeEq i

#print axioms ray_nil
#print axioms certify_pair
#print axioms pairTest.swap
end
end StructureCompetition.Physical45.Radial.FiveReduction
