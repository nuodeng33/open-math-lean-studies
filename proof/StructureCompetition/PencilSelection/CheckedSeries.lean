module

public import StructureCompetition.PencilSelection.JetEnclosure

/-!
# Certified quotient rows and quartic parameters

PAIR-OBSTRUCTION.md §3. The recursion has an independent fuel
parameter. It is exact once at least one recursive step is supplied
for every nonconstant coefficient requested.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def checkedSeries (z : InBox) : ℕ → ℕ → CheckedScalar
  | 0,n => checkedFirst z (revAt 24 n)
  | q+1,n => checkedFirst z (revAt 24 n) -
      checkedSum (fun i => checkedSeries z q i*checkedSecond z (revAt 20 (n-i))) n

def checkedLaurent (z : InBox) (n : ℕ) := checkedSeries z n n

theorem checkedSeries_val (z : InBox) (q n : ℕ) (hn : n ≤ q) :
    (checkedSeries z q n).val = ratioAt (seedF z.val) (seedG z.val) n := by
  have hs := (seed_recipe z.property).standard
  induction q generalizing n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hn
    rw [hs.recur,Finset.sum_range_zero,sub_zero,checkedSeries]
    rfl
  | succ q ih =>
    rw [hs.recur,checkedSeries]
    change (seedF z.val).coeff _ - (checkedSum _ _).val = _
    rw [checkedSum_val]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have ht : i ≤ q := by rw [Finset.mem_range] at hi;omega
    rw [← ih i ht]
    rfl

theorem checkedLaurent_val (z : InBox) (n : ℕ) :
    (checkedLaurent z n).val = ratioAt (seedF z.val) (seedG z.val) n :=
  checkedSeries_val z n n le_rfl

def checkedAlpha (r : ℕ → CheckedScalar) :=
  r 2-(r 9+r 2*r 7+r 3*r 6)/(2*r 7)

def checkedBeta (r : ℕ → CheckedScalar) :=
  r 3-(r 9+r 2*r 7+r 3*r 6)/(2*r 6)

def checkedThree (A B m u v x y k : CheckedScalar) :=
  A*v*k-B*u*k+m*(u*y-v*x)

def checkedPaired (r : ℕ → CheckedScalar) (u v k m : CheckedScalar) :=
  checkedThree (r 6) (r 7) m (u-r 2-checkedAlpha r) (v-r 3-checkedBeta r)
    (r 10+checkedAlpha r*r 8+checkedBeta r*r 7)
    (r 11+checkedAlpha r*r 9+checkedBeta r*r 8) k

theorem checkedPaired_val (r : ℕ → CheckedScalar) (u v k m : CheckedScalar) :
    (checkedPaired r u v k m).val =
      pairedMinor (fun n => (r n).val) u.val v.val k.val m.val := rfl

end
end StructureCompetition.PencilSelection
