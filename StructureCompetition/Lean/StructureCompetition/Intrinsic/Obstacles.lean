module

public import StructureCompetition.Intrinsic.ScalarOrder

/-! Finite intersections of prescribed signs are exactly zero sets with one open inequality. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

open RealProjection SemiGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Obstacle (p : E → Prop) :=
  ∃ r h : E → ℝ, Scalar r ∧ Scalar h ∧ (∀ x, 0 ≤ r x) ∧
    (∀ x, 0 ≤ h x) ∧ (∀ x, h x ≤ 1) ∧ ∀ x, p x ↔ r x = 0 ∧ 0 < h x

namespace Obstacle

variable {p q : E → Prop}

lemma always : Obstacle (fun _ : E => True) :=
  ⟨_,_,Scalar.constant 0,Scalar.constant 1,fun _ => le_rfl,fun _ => zero_le_one,
    fun _ => le_rfl,fun _ => by simp⟩

lemma congr (h : Obstacle p) (he : ∀ x, p x ↔ q x) : Obstacle q :=
  (funext fun x => propext (he x)) ▸ h

lemma and (a : Obstacle p) (b : Obstacle q) : Obstacle (fun x => p x ∧ q x) := by
  obtain ⟨r,h,sr,sh,nr,nh,hu,hp⟩ := a
  obtain ⟨s,g,ss,sg,ns,ng,_,hq⟩ := b
  refine ⟨_,_,sr.add ss,sh.min_value sg,fun x => add_nonneg (nr x) (ns x),
    fun x => le_min (nh x) (ng x),fun x => (min_le_left _ _).trans (hu x),fun x => ?_⟩
  dsimp only
  rw [hp,hq,add_eq_zero_iff_of_nonneg (nr x) (ns x),lt_min_iff]
  exact and_and_and_comm

theorem family {ι : Type*} [Finite ι] {p : ι → E → Prop} (h : ∀ i, Obstacle (p i)) :
    Obstacle (fun x => ∀ i, p i x) := by
  classical
  let := Fintype.ofFinite ι
  have lemma' (s : Finset ι) : Obstacle (fun x => ∀ i ∈ s, p i x) := by
    induction s using Finset.induction with
    | empty => simpa using (always (E := E))
    | insert i s _ ih =>
      exact ((h i).and ih).congr (fun _ => by simp)
  simpa using lemma' Finset.univ

theorem prescribed {f : E → ℝ} (h : Scalar f) (b : Bool) :
    Obstacle (fun x => decide (0 < f x) = b) := by
  have hm := (Scalar.constant 0).max_value h
  cases b
  · refine ⟨_,_,hm,Scalar.constant 1,fun _ => le_max_left _ _,fun _ => zero_le_one,
      fun _ => le_rfl,fun x => ?_⟩
    simp
  refine ⟨_,_,Scalar.constant 0,(Scalar.constant 1).min_value hm,fun _ => le_rfl,
    fun _ => le_min zero_le_one (le_max_left _ _),fun _ => min_le_left _ _,fun x => ?_⟩
  simp [lt_min_iff,lt_max_iff]

end Obstacle

end
end StructureCompetition.Intrinsic
