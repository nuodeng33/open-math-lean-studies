import FolioTwo
namespace Folio
open Finset

def rows : Finset (Option Bool) := {some false,some true,none}

def rem (A B : Row) (R : ℚ) : Row := ⟨R,0,0,-(A.a+B.a),-(A.b+B.b)⟩

def block (A B : Row) (R : ℚ) : Option Bool → Row
  | none => rem A B R
  | some false => A
  | some true => B

theorem all_rows (a : Option Bool) : a ∈ rows := by
  cases a with
  | none => simp [rows]
  | some i => cases i <;> simp [rows]

theorem no_charge (A B : Row) (R : ℚ) (j : Bool) :
    Whole (∑ a ∈ rows, (block A B R a).charge j) := by
  cases j <;> simp [rows,block,rem,Row.charge] <;>
    convert w_zero using 1

theorem allocated (i : Bool) : slots two some (some i) = {i} := by
  ext j
  cases i <;> cases j <;> simp [slots,two]

theorem no_slots : slots two some none = ∅ := by
  ext j
  simp [slots]

theorem singleton_out (r : Row) (i : Bool) :
    isolated r.coeff {i} (two \ {i}) := by
  intro T g ne
  obtain ⟨j,hj⟩ := ne
  have h := (mem_sdiff.mp (g hj)).2
  cases i <;> cases j <;> simp_all [Row.coeff]

theorem residual_out (A B : Row) (R : ℚ) :
    isolated (rem A B R).coeff ∅ (two \ ∅) := by
  intro T _ ne
  obtain ⟨j,hj⟩ := ne
  cases j <;> simp [rem,Row.coeff,hj]

end Folio
