module

public import StructureCompetition.RealProjection.Eliminate

/-! Polynomial maps on products, sums and finite-coordinate families. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

variable {E F G : Type*} [AddCommGroup E] [Module ℝ E]
variable [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]

namespace PMap

variable {f g : E → F} {a : E → ℝ}

theorem const (y : F) : PMap (fun _ : E => y) := fun _ => IsPoly.const _

theorem add (hf : PMap f) (hg : PMap g) : PMap (fun x => f x + g x) := by
  intro l
  simp only [map_add]
  exact (hf l).add (hg l)

theorem sub (hf : PMap f) (hg : PMap g) : PMap (fun x => f x - g x) := by
  intro l
  simp only [map_sub]
  exact (hf l).sub (hg l)

theorem smul (ha : IsPoly a) (hf : PMap f) : PMap (fun x => a x • f x) := by
  intro l
  simp only [map_smul,smul_eq_mul]
  exact ha.mul (hf l)

theorem scalar {f : E → ℝ} (hf : PMap f) : IsPoly f := hf LinearMap.id

lemma sum {ι : Type*} (s : Finset ι) {z : ι → E → F} (h : ∀ i ∈ s, PMap (z i)) :
    PMap (fun x => ∑ i ∈ s, z i x) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    simp only [Finset.sum_insert hi]
    exact h.1.add (ih h.2)

theorem bilinear [FiniteDimensional ℝ F] {H : Type*} [AddCommGroup H] [Module ℝ H]
    (B : F →ₗ[ℝ] G →ₗ[ℝ] H) {v : E → G} (hf : PMap f) (hv : PMap v) :
    PMap (fun x => B (f x) (v x)) := by
  let e := Module.finBasis ℝ F
  have he (x : E) : B (f x) (v x) = ∑ i, e.repr (f x) i • B (e i) (v x) := by
    conv_lhs => rw [← e.sum_repr (f x),map_sum]
    simp only [map_smul,LinearMap.sum_apply,LinearMap.smul_apply]
  simp_rw [he]
  exact sum _ (z := fun i x => e.repr (f x) i • B (e i) (v x))
    fun i _ => smul (hf (e.coord i)) ((linear (B (e i))).comp hv)

theorem proj {ι : Type*} (i : ι) : PMap (fun x : ι → F => x i) :=
  linear (LinearMap.proj (R := ℝ) (φ := fun _ => F) i)

theorem eval [FiniteDimensional ℝ (F →ₗ[ℝ] G)] {L : E → F →ₗ[ℝ] G}
    (hL : PMap L) (hf : PMap f) : PMap (fun x => L x (f x)) :=
  bilinear (LinearMap.id : (F →ₗ[ℝ] G) →ₗ[ℝ] (F →ₗ[ℝ] G)) hL hf

end PMap

theorem IsPoly.sum {ι : Type*} (s : Finset ι) {z : ι → E → ℝ} (h : ∀ i ∈ s, IsPoly (z i)) :
    IsPoly (fun x => ∑ i ∈ s, z i x) :=
  (PMap.sum s (z := z) (fun i hd => (h i hd).as_map)).scalar

end

end StructureCompetition.RealProjection
