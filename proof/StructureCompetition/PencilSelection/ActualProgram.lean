module

public import StructureCompetition.PencilSelection.ShiftSelection

/-!
# Readouts, positions and programs attached to each chosen pair

PENCIL-SELECTION.md §§2–3. Recover both corrected factors in
the same readout space and the original prescribed combination.
The two product slots are read off from the actual products.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open scoped ContDiff


variable {P : Prefix} {F G : ℝ[X]} {R t : ℝ} {s : Selection} {v : Pair}

theorem SelectsAt.separated (h : SelectsAt P F G R v s) :
    separated P (F+s.d) (G+s.e) R :=
  ⟨s.x,s.y,h.distinct,h.sep,h.first.marked,h.second.marked⟩

theorem SelectsAt.plane (h : SelectsAt P F G R v s) :
    P.plane s.p.prod s.q.prod = P.plane (F+s.d) (G+s.e) := by
  have ha := h.first.old
  have hb := h.second.old
  rw [← plane_interpolate P (F := F+s.d) (G := G+s.e) h.distinct,augment_eq ha,
    augment_eq (show _ ∈ augment P.V s.p.prod from old_mem hb)]
  unfold Prefix.plane augment
  rw [sup_right_comm]

theorem SelectsAt.program (h : SelectsAt P F G R v s) :
    Program initial 6 (P.plane s.p.prod s.q.prod) := by
  rw [h.plane]
  exact compose_program (program_V P) (program_separated P h.separated)

theorem SelectsAt.combination (h : SelectsAt P F G R v s) :
    C v.1*F+C v.2*G ∈ P.plane s.p.prod s.q.prod := by
  rw [h.plane]
  apply (mem_plane P).mpr
  exact ⟨v.1,v.2,0,P.V.zero_mem,by rw [zero_add,mul_add,mul_add (C v.2),
    add_add_add_comm,h.keeps,add_zero]⟩

theorem SelectsAt.rows (h : SelectsAt P F G R v s) (n : ℕ) (hn : 7 ≤ n) :
    (F+s.d).coeff n = F.coeff n ∧ (G+s.e).coeff n = G.coeff n :=
  ⟨high_preserved P h.low1 _ hn,high_preserved P h.low2 _ hn⟩

theorem IsMark.position_eq {d e : ℝ[X]} {g : Partners}
    (h : IsMark P (F+d) (G+e) t g) (hd : d ∈ P.D) (he : e ∈ P.D)
    (hg : G.Monic) (hn : G.natDegree = 20) : position F g.prod = t := by
  have hv := prefix_vanish h.old (by decide : 12 < 20)
  have hy : G.coeff 20 = 1 := hn ▸ hg.coeff_natDegree
  rw [coeff_sub,coeff_add,coeff_C_mul,high_preserved P hd _ (by decide),
    high_preserved P he _ (by decide),hy,mul_one] at hv
  unfold position
  linarith

theorem SelectsAt.positions (h : SelectsAt P F G R (1,t) s)
    (hg : G.Monic) (hn : G.natDegree = 20) : atPositions P F G t s.x s.y :=
  ⟨h.distinct,s.p.prod,s.q.prod,h.first.genuine,h.second.genuine,
    h.first.position_eq h.low1 h.low2 hg hn,h.second.position_eq h.low1 h.low2 hg hn,
    by simpa only [map_one,one_mul] using h.combination⟩

end
end StructureCompetition.PencilSelection
