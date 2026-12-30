module

public import LogRank.ArcGateBase

/-! The positive diagonal coordinates intertwine weighted and unweighted concatenation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
variable {Z : Type} [Fintype Z] {d : ℕ}
    {f g : Coef Z d} {G H J P : Op Z d} {B : Bi Z d}

namespace GateProof

def massAt (a : Key Z d) := present a * Sobolev.w a.val.length

theorem empty_mass (Z : Type) (d : ℕ) : massAt (empty Z d) = 0 := by
  simp [massAt,present]

theorem stem_eq (Z : Type) [Fintype Z] (d : ℕ) :
    stem Z d = diagonal massAt := by
  rw [stem,Sobolev.down,diagonal_mul_diagonal]
  rfl

theorem single_at (f : Coef Z d) (a : Key Z d) :
    ((stem Z d)ᵀ *ᵥ f) a = massAt a * f a := by
  rw [stem_eq,diagonal_transpose,mulVec_diagonal]

theorem double_at (f : Coef Z d) (a b : Key Z d) :
    ((forked Z d)ᵀ *ᵥ f) (a,b) =
      (massAt a * massAt b) * (cut Z d *ᵥ f) (a,b) := by
  rw [forked,stem_eq,Sobolev.kron_diag,transpose_mul,diagonal_transpose,
    transpose_transpose,← mulVec_mulVec,mulVec_diagonal]

theorem zero_stem (a : Key Z d) :
    stem Z d (empty Z d) a = 0 := by
  rw [stem,diagonal_mul]
  simp [present]

theorem read_link (a b i : Key Z d) :
    Arc.link Z d i (a,b) * (massAt a * massAt b) = shared (stem Z d) i (a,b) := by
  rw [Arc.link,Sobolev.blend,Sobolev.up,Sobolev.kron_diag,mul_diagonal,
    shared_entry,shared_entry,stem_eq,diagonal_transpose,
    Sobolev.down_symm,Sobolev.down,diagonal_mul,diagonal_mul]
  by_cases hi : i = empty Z d
  · by_cases ha : a = empty Z d
    · simp [ha,empty_mass,present]
    have hh : (empty Z d).val ≠ a.val ++ b.val := by
      simpa [empty,Subtype.ext_iff] using
        (show ¬(a.val = [] ∧ b.val = []) from fun h => ha (Subtype.ext h.1))
    simp [hi,empty_mass,merge_zero _ _ _ hh]
  have he : massAt i = Sobolev.w i.val.length := by simp [massAt,present,hi]
  rw [he,massAt,massAt]
  have ha := (Sobolev.w_pos a.val.length).ne'
  have hb := (Sobolev.w_pos b.val.length).ne'
  field_simp
  unfold present
  split_ifs <;> simp

theorem stem_product (f g : Coef Z d) :
    (stem Z d)ᵀ *ᵥ concat (clean f) (clean g) =
      Arc.link Z d *ᵥ Moment.tens ((stem Z d)ᵀ *ᵥ f) ((stem Z d)ᵀ *ᵥ g) := by
  rw [← shared_pair]
  funext i
  refine sum_congr rfl ?_
  rintro ⟨a,b⟩ _
  simp only [Moment.tens,single_at,← read_link]
  ring

end GateProof

end LogRank.Square.Fast.Arc
