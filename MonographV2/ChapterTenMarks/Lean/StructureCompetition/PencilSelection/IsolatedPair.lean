module

public import StructureCompetition.PencilSelection.ReadingLimits

/-!
# Isolation of the first direction for every nearby pair

ONE-DIRECTION-SHARED.md §3. At the reference point require an actual
first product. Near this point, whenever the first direction remains
a product, no independent product survives in its two-plane.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure IsolatedPair (P : Prefix) (A G : ℝ[X]) : Prop where
  residue : P.h ≠ 0
  standard : StandardPair A G
  head : oneProduct P.V A
  lower : G ∈ P.V*P.V
  separate : ∀ {l : Observers}, Scans P (reference P) l →
    DistinctReadings (observingGauge P (reference P) l) (observe l A) (observe l G)

theorem seed_isolated (z : InBox) : IsolatedPair (seedPrefix z.val) (seedA z.val) (seedG z.val) := by
  have hr := seed_recipe z.property
  obtain ⟨hm,hd⟩ := seedA_monic z.val
  exact ⟨hr.residue,⟨hm,hd,hr.standard.second,hr.standard.deg2⟩,
    by simpa using mark_product _ (seedA_mark z.val),hr.square.2,fun h => h.distinct z⟩

variable {P : Prefix} {B : ℕ → Data} {D : Data} {l : Observers}
  {A G f g : ℝ[X]} {p q : ℕ → ℝ[X]}

theorem Scans.unique_direction (h : Scans P D l)
    (ht : DistinctReadings (observingGauge P D l) (observe l f) (observe l g))
    (hp : oneProduct D.v f) (c : ℝ) : ¬ oneProduct D.v (g-C c*f) := by
  intro he
  by_cases hz : c = 0
  · rw [hz,map_zero,zero_mul,sub_zero] at he
    exact ht.atInfinity (h.pass he).1
  have hi := scale_product he (-c⁻¹)
  rw [mul_sub,← mul_assoc,← map_mul,
    show -c⁻¹*c = -1 by rw [neg_mul,inv_mul_cancel₀ hz],
    show C (-1:ℝ) = (-1:ℝ[X]) by simp,neg_one_mul,sub_neg_eq_add,add_comm] at hi
  exact neg_ne_zero.mpr (inv_ne_zero hz) (h.unique_mark ht hp hi)

theorem IsolatedPair.no_second (h : IsolatedPair P A G) (hb : AlongPrefix P B)
    (hp : CoeffLimit p A) (hq : CoeffLimit q G)
    (hm : ∀ᶠ n in atTop, oneProduct (B n).v (p n)) :
    ∀ᶠ n in atTop, ∀ c : ℝ, ¬ oneProduct (B n).v (q n-C c*p n) := by
  obtain ⟨r,l,hr⟩ := hb.observers h.residue
  filter_upwards [hr.moving,hr.persist hp hq (h.separate hr.limit),hm] with n hs hd ht
  exact hs.unique_direction hd ht

end
end StructureCompetition.PencilSelection
