module

public import StructureCompetition.PencilSelection.Vectors

/-!
# Real marks from the projected square equation

TWO-MARK-PROJECTION.md §1. The first three rows fix three of the
four difference coordinates. The remaining free real number is s.
No coordinate is dropped when restoring an actual polynomial.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def Entry.input (E : Entry) (s : ℝ) : Quad :=
  ⟨Real.sqrt E.p,s*Real.sqrt E.p,E.b.1/Real.sqrt E.p,E.b.2/Real.sqrt E.p⟩

def Entry.achieved (E : Entry) (P : Prefix) (s : ℝ) : Rows :=
  ⟨E.p,2*E.b.1,2*E.b.2,2*s*E.b.1-P.u*E.p*s^2,2*s*E.b.2-P.v*E.p*s^2,
    2*crossTerm E.b/E.p-P.h*E.p*s^2⟩

variable (P : Prefix) {E : Entry}

theorem input_polar (hp : 0 < E.p) (s : ℝ) :
    polar P.u P.v P.h (E.input s) (E.input s) = E.achieved P s := by
  have ha := Real.sqrt_pos.mpr hp
  have he := Real.sq_sqrt hp.le
  simp only [polar,Entry.input,Entry.achieved,crossTerm]
  congr 1
  · exact (pow_two _).symm.trans he
  · field_simp; ring
  · field_simp; ring
  · field_simp
    rw [he]
    ring
  · field_simp
    rw [he]
    ring
  field_simp
  rw [he,show Real.sqrt E.p ^ 4 = E.p^2 by rw [show 4=2*2 from rfl,pow_mul,he]]
  ring

lemma four_low (x y z : ℝ) :
    4 * P.low x y z = P.low (4*x) (4*y) (4*z) := by
  simp only [Prefix.low,map_mul,map_ofNat]
  ring

theorem discrepancy (hh : P.h ≠ 0) (E : Entry) (s : ℝ) :
    P.rows E.rows-P.rows (E.achieved P s) = 4 * E.error P s := by
  rw [error_formula P hh,four_low]
  let q := E.achieved P s
  have hx : 4 * ((E.z.1-s*E.b.1+P.u/2*E.p*s^2)/2) = E.rows.x-q.x := by
    simp only [Entry.rows,q,Entry.achieved]
    ring
  have hy : 4 * ((E.z.2-s*E.b.2+P.v/2*E.p*s^2)/2) = E.rows.y-q.y := by
    simp only [Entry.rows,q,Entry.achieved]
    ring
  have hz : 4 * ((E.w-crossTerm E.b/E.p+P.h/2*E.p*s^2)/2) = E.rows.z-q.z := by
    simp only [Entry.rows,q,Entry.achieved]
    ring
  rw [hx,hy,hz]
  simp only [Prefix.rows,Prefix.low,map_sub,Entry.rows,q,Entry.achieved]
  ring

theorem difference_square (hh : P.h ≠ 0) (hp : 0 < E.p) (s : ℝ) :
    ∃ D ∈ P.U, P.rows E.rows - D^2 - 4*E.error P s ∈ P.V := by
  have h := polar_mem P (E.input s) (E.input s)
  rw [input_polar P hp,← pow_two] at h
  refine ⟨_,operand_mem P (E.input s),?_⟩
  rw [← discrepancy P hh]
  rw [show ∀ a b c : ℝ[X], a-b-(a-c) = -(b-c) by intros; ring]
  exact P.V.neg_mem h

def squareAt (P : Prefix) (F G : ℝ[X]) (t : ℝ) (E : Entry) : Prop :=
  ∃ f ∈ P.U, 4*(P.T+f)^2-4*(F+C t*G)-P.rows E.rows ∈ P.V

lemma four_remove {p : ℝ[X]} (h : 4*p ∈ P.V) : p ∈ P.V := by
  have he : C (1/4:ℝ) * (4:ℝ[X]) = 1 := by
    rw [← show C (4:ℝ) = (4:ℝ[X]) by rw [map_ofNat],← map_mul]
    norm_num
  simpa only [← mul_assoc,he,one_mul] using mul_C_mem (1/4) h

theorem repaired {F G : ℝ[X]} {t : ℝ} (hh : P.h ≠ 0) (hp : 0 < E.p) (s : ℝ)
    (h : squareAt P F G t E) : mark P (F+E.error P s) G t := by
  obtain ⟨f,hf,he⟩ := h
  obtain ⟨D,hd,hz⟩ := difference_square P hh hp s
  let d := C (1/2:ℝ) * D
  have hd' : d ∈ P.U := mul_C_mem _ hd
  have h2 : 2*d = D := half_mul _
  apply mark_of_offsets P (P.U.add_mem hf hd') (P.U.sub_mem hf hd')
  apply four_remove P
  convert P.V.neg_mem (P.V.add_mem he hz) using 1
  rw [← h2]
  ring

end
end StructureCompetition.PencilSelection
