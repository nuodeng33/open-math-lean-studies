module

public import StructureCompetition.SevenMarks.Infinity

/-!
# The complete program associated with two distinct real positions

SEVEN-MARK-MAX.md §1. This includes an ordered pair involving
infinity. Every term of the last old readout is retained.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

variable (d : Data)

theorem Data.old_rows (h : d.P.h ≠ 0) (q : Coords) :
    (d.P.rows (readRows q.2.1)+oldValue d.P q.2.2).natDegree ≤ 16 :=
  (natDegree_add_le ..).trans (max_le (rows_cap h _)
    ((bounded_V _ _ (old_value_mem _ _)).trans (by decide)))

theorem Data.frame_bound (h : d.P.h ≠ 0) (q : Coords) : (frame d.P q).natDegree ≤ 20 := by
  rw [frame,add_assoc]
  have hi := natDegree_mul_le (p:=d.P.T) (q:=d.P.operand (readQuad q.1)) |>.trans
    (Nat.add_le_add (degree_T _).le (bounded_U _ _ (operand_mem _ _)))
  exact (natDegree_add_le ..).trans (max_le hi ((d.old_rows h q).trans (by decide)))

theorem Data.standard (h : d.P.h ≠ 0) : StandardPair d.F d.G := by
  have ht : (d.P.T^2).natDegree = 24 := by rw [natDegree_pow,degree_T]
  obtain ⟨hm,hf⟩ := monic_extend ((monic_T _).pow 2) ht
    ((d.frame_bound h d.a).trans_lt (by decide))
  have hs : (d.P.T*d.P.operand d.w).natDegree = 20 := by
    rw [(monic_T _).natDegree_mul d.operand.2.1,degree_T,d.operand.2.2]
  obtain ⟨hn,hg⟩ := monic_extend ((monic_T _).mul d.operand.2.1) hs
    ((d.old_rows h d.b).trans_lt (by decide))
  have hq : d.G = d.P.T*d.P.operand d.w +
      (d.P.rows (readRows d.b.2.1)+oldValue d.P d.b.2.2) := add_assoc _ _ _
  rw [F,assembly_eq,hq]
  exact ⟨hm,hf,hn,hg⟩

theorem Data.weak (h : d.P.h ≠ 0) : PairAt d.P d.F d.G := by
  refine ⟨d.standard h,?_,frame_square h _⟩
  rw [F,assembly_eq,pow_two]
  exact (d.P.V*d.P.V).add_mem (mul_mem_mul (T_mem _) (T_mem _)) (frame_square h _)

theorem Data.output_degree (h : d.P.h ≠ 0) : d.Y.Monic ∧ d.Y.natDegree = 44 := by
  have hs := d.standard h
  have hp : (d.F*d.G).natDegree = 44 := by
    rw [hs.first.natDegree_mul hs.second,hs.deg1,hs.deg2]
  exact monic_extend (hs.first.mul hs.second) hp
    ((bounded_V _ _ (old_value_mem _ _)).trans_lt (by decide))

theorem Data.mixed {t : ℝ} (hm : mark d.P d.F d.G t) (hi : LowMark d.P d.G) :
    Program d.P.V 2 (d.P.plane d.F d.G) := by
  obtain ⟨u,hu,v,hv,_,_,he⟩ := hi
  let V := augment d.P.V d.G
  have hm' := oneProduct_mono (mark_product d.P hm) (show d.P.V ≤ V from le_sup_left)
  have hp : Program d.P.V 1 V :=
    program_extend Program.start (show oneProduct d.P.V d.G from ⟨_,hu,_,hv,he⟩)
  have hc : d.F-(d.F+C t*d.G) ∈ V := by
    rw [show d.F-(d.F+C t*d.G) = -(C t*d.G) by ring]
    exact V.neg_mem (mul_C_mem _ (new_mem _ _))
  rw [Prefix.plane,augment_eq hc]
  exact program_extend hp hm'

theorem Data.two_marks {p q : Option ℝ} (hp : p ∈ d.positions) (hq : q ∈ d.positions)
    (hn : p ≠ q) : Program d.P.V 2 (d.P.plane d.F d.G) := by
  cases p <;> cases q
  · exact (hn rfl).elim
  · exact d.mixed hq hp
  · exact d.mixed hp hq
  exact program_marks d.P (fun he => hn (congrArg some he)) hp hq

theorem Data.genuine {p q : Option ℝ} (hp : p ∈ d.positions) (hq : q ∈ d.positions)
    (hn : p ≠ q) : ∃ R, Program initial 7 R ∧ d.Y ∈ R := by
  have pr := compose_program (program_V _) (d.two_marks hp hq hn)
  exact ⟨_,pr.gate (plane_left _ _ _) (plane_right _ _ _),
    (augment _ _).add_mem (new_mem _ _) (old_mem (V_le_plane _ _ _ (old_value_mem _ _)))⟩

end
end StructureCompetition.SevenMarks
