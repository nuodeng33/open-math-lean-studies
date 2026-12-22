module

public import StructureCompetition.PencilSelection.GuardPath

/-!
# The genuine guarded outputs and their zero pair penalty

PAIR-OBSTRUCTION.md §6. Add the prefix residue test as in the
original weak chart. Requiring two actual marks is allowed in
this subfamily. Input translation and both leading scalars are
restored without changing joint feasibility.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def GuardedMarks (Q : RawPencil) := Q.P.h ≠ 0 ∧ separated Q.P Q.F Q.G 0

def guardedImage : Set Ambient :=
  {x | ∃ Q : RawPencil, GuardedMarks Q ∧
    ∃ z ∈ Q.old, coefficients (Q.f*Q.g+z) = x}

variable {Q : RawPencil} {F G z : ℝ[X]} {P : Prefix} {a : ℝ}

theorem GuardedMarks.exact (h : GuardedMarks Q) : ExactMarks Q.P Q.F Q.G :=
  ⟨Q.standard,Q.first,Q.second,h.2⟩

theorem GuardedMarks.joint (h : GuardedMarks Q) : Joint24 Q.f Q.g := by
  obtain ⟨_,_,V,hV,hf,hg⟩ := h.exact.joint.translate Q.t
  exact ⟨Q.degree_first.le,Q.degree_second.trans_le (by decide),V,hV,
    mul_C_mem _ hf,mul_C_mem _ hg⟩

theorem GuardedMarks.zero (h : GuardedMarks Q) (z : ℝ[X]) : pairPenalty Q z = 0 := by
  rw [pairPenalty,h.joint.zero,mul_zero]

theorem RawPencil.translated (Q : RawPencil) (v : ℝ[X]) :
    Q.f*Q.g+taylor Q.t v = taylor Q.t (C (Q.a*Q.b)*(Q.F*Q.G)+v) := by
  rw [f,g,map_add,taylor_mul,taylor_C,map_mul,taylor_mul]
  ring

theorem guarded_marked : guardedImage ⊆ markedImage := by
  rintro _ ⟨Q,h,z,hz,rfl⟩
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
  exact ⟨_,⟨Q.P,Q.F,Q.G,w,Q.a*Q.b,Q.t,Q.standard,h.2,hw,mul_ne_zero Q.ha Q.hb,
    Q.translated w⟩,rfl⟩

theorem guarded_ordinary : guardedImage ⊆ ordinaryImage := by
  rintro _ ⟨Q,h,z,hz,rfl⟩
  obtain ⟨w,hw,rfl⟩ := Submodule.mem_map.mp hz
  have hc := square_centered Q.first
  have ho := Q.guards.ordinary Q.standard hc h.exact.joint
  exact ⟨_,⟨Q.F,Q.G,w,Q.a*Q.b,Q.t,Q.standard,hc,ho,
    by rw [recovered_weak Q.standard Q.first Q.second]; exact hw,
    mul_ne_zero Q.ha Q.hb,Q.translated w⟩,rfl⟩

theorem ExactMarks.guarded_image (h : ExactMarks P F G) (hh : P.h ≠ 0)
    (hc : PairGuards F G) (hz : z ∈ P.V) (ha : a ≠ 0) (t : ℝ) :
    coefficients (taylor t (C a*(F*G)+z)) ∈ guardedImage := by
  let Q : RawPencil := ⟨P,F,G,h.standard,h.first,h.second,hc,a,1,t,ha,one_ne_zero⟩
  refine ⟨Q,⟨hh,h.sep⟩,taylor t z,Submodule.mem_map_of_mem hz,?_⟩
  rw [Q.translated]
  change coefficients (taylor t (C (a*1)*(F*G)+z)) = _
  rw [mul_one]

theorem guarded_nonempty : guardedImage.Nonempty := by
  have hs := genuine_marks.1.restore genuine_marks.2
    (genuine_restore.1.trans_ne one_ne_zero) 0
  rw [genuine_restore.2.1,genuine_restore.2.2] at hs
  exact ⟨_,hs.guarded_image (genuine_feasible.1.trans_ne one_ne_zero) genuine_guards
    genuinePrefix.V.zero_mem one_ne_zero 0⟩

end
end StructureCompetition.PencilSelection
