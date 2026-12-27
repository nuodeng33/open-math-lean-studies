module

public import StructureCompetition.ThreeShared.Compact

/-! At the first four stages the degree bounds single out the entire limiting subspace. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

lemma drop_top {S : Reg} {p q : ℝ[X]} {d : ℕ}
    (hs : bounded S d) (hq : d < q.natDegree) (hp : p ∈ augment S q)
    (hd : p.natDegree < q.natDegree) : p ∈ S := by
  obtain ⟨r,hr,a,rfl⟩ := mem_augment.mp hp
  by_cases ha : a=0
  · simpa only [ha,zero_smul,add_zero] using hr
  have he : (a • q).natDegree = q.natDegree :=
    natDegree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero ha)
  have hl := (hs r hr).trans_lt hq
  rw [natDegree_add_eq_right_of_natDegree_lt (hl.trans_eq he.symm),he] at hd
  exact (lt_irrefl _ hd).elim

lemma low_V {p : ℝ[X]} (hp : p ∈ W) (hd : p.natDegree < 20) : p ∈ V := by
  have hw : p ∈ W := hp
  have hg : bounded (augment V G) 20 :=
    bounded_augment (bounded_mono (bounded_V P) (by decide)) G_degree.le
  have hg' := drop_top hg (by rw [A_degree]; decide) hw (by rw [A_degree]; omega)
  exact drop_top (bounded_V P) (by rw [G_degree]; decide) hg' (by rwa [G_degree])

lemma low_U {p : ℝ[X]} (hp : p ∈ W) (hd : p.natDegree < 12) : p ∈ P.U :=
  drop_top (bounded_U P) (by rw [degree_T]; decide) (low_V hp (by omega))
    (by rwa [degree_T])

lemma low_early {p : ℝ[X]} (hp : p ∈ W) (hd : p.natDegree < 8) : p ∈ early :=
  drop_top (program_degree program_early) (by rw [degree_H]; decide) (low_U hp (by omega))
    (by rwa [degree_H])

structure Admissible (S : Reg) : Prop where
  low : ∀ p ∈ S, p.natDegree < 20 → p ∈ W
  square : S ⊓ (fifth*fifth) ≤ W

theorem tower_admissible (k : ℕ) : Admissible (tower k) :=
  ⟨fun _ h hd => truncate (i:=0) h (by omega),(fifth_intersection k).le⟩

structure Aligned (k : ℕ) (S : Reg) extends MovingFlag (6+k) S where
  shape : Admissible S

namespace Aligned

variable {k : ℕ} {S : Reg} (D : Aligned k S)

lemma limit_degrees (i : ℕ) (hi : i ≤ 6+k) : bounded (limits (D.layer i)) (2^i) :=
  limits_bound (fun n => program_degree (D.runs i hi n))

theorem first_eq (n : ℕ) : D.layer 1 n = first :=
  one_full (D.runs 1 (by omega) n) (D.ranks 1 (by omega) n)

theorem limit_E : limits (D.layer 2) = early := by
  apply eq_of_le_of_finrank_le
  · intro p hp
    have hd := D.limit_degrees 2 (by omega) _ hp
    exact low_early (D.shape.low p (D.inside 2 (by omega) hp) (hd.trans_lt (by decide)))
      (hd.trans_lt (by decide))
  · rw [rank_early]
    exact D.large 2 (by omega)

theorem limit_U : limits (D.layer 3) = P.U := by
  apply eq_of_le_of_finrank_le
  · intro p hp
    have hd := D.limit_degrees 3 (by omega) _ hp
    exact low_U (D.shape.low p (D.inside 3 (by omega) hp) (hd.trans_lt (by decide)))
      (hd.trans_lt (by decide))
  · rw [rank_U]
    exact D.large 3 (by omega)

theorem limit_V : limits (D.layer 4) = V := by
  apply eq_of_le_of_finrank_le
  · intro p hp
    have hd := D.limit_degrees 4 (by omega) _ hp
    exact low_V (D.shape.low p (D.inside 4 (by omega) hp) (hd.trans_lt (by decide)))
      (hd.trans_lt (by decide))
  · rw [rank_V]
    exact D.large 4 (by omega)

lemma has_one (i : ℕ) (hi : i ≤ 6+k) (n : ℕ) : (1:ℝ[X]) ∈ D.layer i n :=
  program_contains (D.runs i hi n) initial_one

lemma next_square (i : ℕ) (hi : i < 6+k) (n : ℕ) :
    D.layer (i+1) n ≤ D.layer i n * D.layer i n :=
  one_step_mem_square (D.next i hi n) (D.has_one i hi.le n)

end Aligned

end
end StructureCompetition.ThreeShared
