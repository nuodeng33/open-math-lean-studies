module

public import StructureCompetition.PencilSelection.AllTargets

/-!
# Using the full dyadic box to enclose raw factor rows

PAIR-OBSTRUCTION.md §§3–5. Use the verified first-difference bound on
each row before constructing the Laurent quotient. The unknown target
may correspond to any point of the closed parameter box.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def jetEnclosure (u : DyadicJet) : Enclosure :=
  ⟨u.center*jetUnit/jetScale u.weight,u.slope*2^124+1,true⟩

theorem JetModels.enclosed {p : SeedVector} {u : DyadicJet} {f : SeedVector → ℝ}
    (h : JetModels p u f) {x : SeedVector} (hx : x ∈ jetBox p) : (jetEnclosure u).holds (f x) := by
  intro _
  have hs := mul_le_mul_of_nonneg_right (h.to_center hx) jetUnit_pos.le
  conv_lhs at hs =>
    rhs
    rw [← abs_of_pos jetUnit_pos]
  rw [← abs_mul,sub_mul,DyadicJet.value,div_mul_eq_mul_div,
    mul_assoc (u.slope:ℝ),show jetRadius*jetUnit=(2:ℝ)^124 by norm_num [jetRadius,jetUnit]] at hs
  have he : jetScale u.weight ≠ 0 := by
    intro hz
    exact (jetScale_pos u.weight).ne' (by rw [hz,Int.cast_zero])
  have hh := rounded_integer (u.center*jetUnit) _ he
  rw [Int.cast_mul,Int.cast_natCast] at hh
  have ht := (abs_add_le ..).trans (add_le_add hs hh)
  rw [sub_add_sub_cancel] at ht
  simpa only [jetEnclosure,Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] using ht

def checkedRow {P : JetPoly} {f : SeedVector → ℝ[X]} (h : PolyModels seedCenter P f)
    (z : InBox) (n : ℕ) : CheckedScalar :=
  ⟨_,_,(h.row n).enclosed z.property⟩

def checkedFirst := checkedRow (show seedGood jetSeed from jetSeed_ok).first
def checkedSecond := checkedRow (show seedGood jetSeed from jetSeed_ok).second

theorem checkedFirst_val (z : InBox) (n : ℕ) :
    (checkedFirst z n).val = (seedF z.val).coeff n := rfl

theorem checkedSecond_val (z : InBox) (n : ℕ) :
    (checkedSecond z n).val = (seedG z.val).coeff n := rfl

def checkedZero : CheckedScalar := ⟨0,⟨0,0,true⟩,by intro _;simp⟩

def checkedSum (f : ℕ → CheckedScalar) : ℕ → CheckedScalar
  | 0 => checkedZero
  | n+1 => checkedSum f n+f n

theorem checkedSum_val (f : ℕ → CheckedScalar) (n : ℕ) :
    (checkedSum f n).val = ∑ i ∈ Finset.range n, (f i).val := by
  induction n with
  | zero => rw [Finset.sum_range_zero];rfl
  | succ n ih => rw [Finset.sum_range_succ,← ih];rfl

end
end StructureCompetition.PencilSelection
