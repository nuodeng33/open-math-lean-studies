module

public import StructureCompetition.SevenMarks.Actual

/-!
# The position bound for the literal single-product condition

SEVEN-MARK-MAX.md §1. The two factors of the candidate product are
arbitrary old readouts. Normalization is deduced from the leading rows.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

def Data.target (d : Data) : Option ℝ → ℝ[X]
  | none => d.G
  | some x => d.F + C x*d.G

def Data.actual (d : Data) := {p | oneProduct d.P.V (d.target p)}

variable (d : Data)

theorem Data.low_product (h : d.P.h ≠ 0) (hm : oneProduct d.P.V d.G) : LowMark d.P d.G := by
  obtain ⟨a,ha,b,hb,he⟩ := hm
  have hs := d.standard h
  have ht : (d.G-a*b).natDegree < 20 := (bounded_V d.P _ he).trans_lt (by decide)
  have hd : (a*b).natDegree = 20 := by
    have hh := natDegree_sub_eq_left_of_natDegree_lt (p:=d.G)
      (ht.trans_eq hs.deg2.symm)
    rw [sub_sub_cancel,hs.deg2] at hh
    exact hh
  have hu := coeff_eq_zero_of_natDegree_lt ht
  rw [coeff_sub,hs.topG,sub_eq_zero] at hu
  apply low_product_mark ha hb hd
  rwa [monicAt,← hu,inv_one,map_one,one_mul]

theorem Data.exact (h : d.P.h ≠ 0) : d.actual = d.positions := by
  ext p
  cases p with
  | none =>
    change oneProduct d.P.V d.G ↔ LowMark d.P d.G
    refine ⟨d.low_product h,?_⟩
    rintro ⟨a,ha,b,hb,_,_,he⟩
    exact ⟨_,ha,_,hb,he⟩
  | some t =>
    change oneProduct d.P.V (d.F+C t*d.G) ↔ mark d.P d.F d.G t
    refine ⟨?_,mark_product _⟩
    rintro ⟨a,ha,b,hb,he⟩
    apply product_mark ha hb
    · exact mem_augment.mpr ⟨_,he,1,by rw [one_smul,sub_add_cancel]⟩
    have hs := d.standard h
    rw [coeff_add,coeff_C_mul,hs.topF,coeff_eq_zero_of_natDegree_lt (hs.deg2.trans_lt (by decide)),
      mul_zero,add_zero]

theorem seven_bound (h : d.P.h ≠ 0) (hf : d.actual.Finite) :
    d.actual.ncard ≤ 7 ∧ ∀ x ∈ d.actual, ∀ y ∈ d.actual, x ≠ y →
      ∃ S, Program initial 7 S ∧ d.Y ∈ S := by
  rw [d.exact h] at hf ⊢
  exact ⟨d.seven_positions h hf,fun _ hx _ hy hn => d.genuine hx hy hn⟩

end
end StructureCompetition.SevenMarks
