module

public import StructureCompetition.Triangulation.Definitions
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval

/-! A fixed polynomial description gives a common degree bound after parameter specialization. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open MvPolynomial

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

lemma coord_sum (x : ι → ℝ) : ∑ i, x i • (Pi.single i 1 : ι → ℝ) = x := by
  funext i
  rw [Finset.sum_apply]
  simp [Pi.single_apply]

lemma linear_form (l : E × (ι → ℝ) →ₗ[ℝ] ℝ) (a : E) (x : ι → ℝ) :
    l (a,x) = l (a,0) + ∑ i, x i * l (0,Pi.single i 1) := by
  have eq : (a,x) = (a,(0 : ι → ℝ)) +
      ∑ i, x i • ((0:E),(Pi.single i 1 : ι → ℝ)) := by
    apply Prod.ext
    · change a = a + (LinearMap.fst ℝ E (ι → ℝ)) _
      simp [map_sum]
    change x = 0 + (LinearMap.snd ℝ E (ι → ℝ)) _
    simp [map_sum,coord_sum]
  conv_lhs => rw [eq]
  simp only [map_add,map_sum,map_smul,smul_eq_mul]

lemma degree_uniform {f : E × (ι → ℝ) → ℝ} (hf : IsPoly f) :
    ∃ d : ℕ, ∀ a : E, ∃ p : MvPolynomial ι ℝ, p.totalDegree ≤ d ∧
      ∀ x, eval x p = f (a,x) := by
  induction hf with
  | const c => exact ⟨0,fun _ => ⟨C c,by simp,fun x => by simp⟩⟩
  | linear l =>
    refine ⟨1,fun a => ⟨C (l (a,0)) +
      ∑ i, X i * C (l (0,Pi.single i 1)),?_,?_⟩⟩
    · apply (totalDegree_add ..).trans
      refine max_le (by simp) (totalDegree_finsetSum_le fun i _ => ?_)
      exact (totalDegree_mul ..).trans (by simp)
    intro x
    rw [linear_form l a x]
    simp
  | add _ _ u v =>
    obtain ⟨d,h⟩ := u
    obtain ⟨e,g⟩ := v
    refine ⟨max d e,fun a => ?_⟩
    obtain ⟨p,hp,hf⟩ := h a
    obtain ⟨q,hq,hg⟩ := g a
    exact ⟨p+q,(totalDegree_add ..).trans (max_le_max hp hq),fun x => by
      rw [map_add,hf,hg]⟩
  | mul _ _ u v =>
    obtain ⟨d,h⟩ := u
    obtain ⟨e,g⟩ := v
    refine ⟨d+e,fun a => ?_⟩
    obtain ⟨p,hp,hf⟩ := h a
    obtain ⟨q,hq,hg⟩ := g a
    exact ⟨p*q,(totalDegree_mul ..).trans (Nat.add_le_add hp hq),fun x => by
      rw [map_mul,hf,hg]⟩

end
end StructureCompetition.Triangulation
