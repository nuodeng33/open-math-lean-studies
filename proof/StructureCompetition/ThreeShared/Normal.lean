module

public import StructureCompetition.ThreeShared.Quartic

/-! Recover an actual moving normal prefix. Higher terms in the approximants are retained. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

namespace Aligned

variable {k : ℕ} {S : Reg} (D : Aligned k S)

theorem generator (i : ℕ) (hi : i < 6+k) (p : ℝ[X])
    (hp : p ∈ limits (D.layer (i+1))) (hd : 2^i < p.natDegree) :
    ∃ x : ℕ → ℝ[X], CoeffLimit x p ∧ ∀ᶠ n in atTop,
      x n ∈ D.layer i n * D.layer i n ∧ D.layer (i+1) n = augment (D.layer i n) (x n) := by
  obtain ⟨x,hx,h⟩ := hp
  have hn : p.coeff p.natDegree ≠ 0 := by
    rw [coeff_natDegree]
    apply leadingCoeff_ne_zero.mpr
    rintro rfl
    simp at hd
  refine ⟨x,hx,?_⟩
  filter_upwards [h,(hx _).eventually_ne hn] with n hmem hne
  have out : x n ∉ D.layer i n :=
    above_bound (program_degree (D.runs i hi.le n))
      (hd.trans_le (le_natDegree_of_ne_zero hne))
  exact ⟨D.next_square i hi n hmem,step_span (D.runs i hi.le n) (D.next i hi n)
    (D.ranks i hi.le n) (D.ranks (i+1) hi n) hmem out⟩

theorem normal : NormalPrefix P (D.layer 4) := by
  obtain ⟨τ,ht,h2⟩ := D.quartic
  obtain ⟨u,hu,h3⟩ := D.generator 2 (by omega) H
    (by rw [D.limit_U]; exact H_mem P) (by rw [degree_H]; decide)
  obtain ⟨v,hv,h4⟩ := D.generator 3 (by omega) T
    (by rw [D.limit_V]; exact T_mem P) (by rw [degree_T]; decide)
  refine ⟨τ,u,v,ht,hu,hv,?_⟩
  filter_upwards [h2,h3,h4] with n hE hU hV
  rw [hE] at hU
  rw [hU.2] at hV
  exact ⟨hU.1,hV⟩

theorem layer_product (i : ℕ) (hi : i < 6+k) {f : ℝ[X]} (h : f ∈ limits (D.layer (i+1))) :
    Approaches (fun n => D.layer i n * D.layer i n) f :=
  limits_mono (S:=D.layer (i+1)) (T:=fun n => D.layer i n * D.layer i n)
    (Eventually.of_forall (D.next_square i hi)) h

end Aligned

end
end StructureCompetition.ThreeShared
