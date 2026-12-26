import PrefixPhysicalRank
import BudgetAsymptotics.Gates
open Polynomial MF25.DoubleOrbit.Chart
namespace MF25.PrefixFreedom
open MultiplicationBudget MultiplicationBudget.BudgetAsymptotics.Circuit
noncomputable section
variable {r : ℕ} {z : E r} {a b : Term (r+1)} {V : Space ℝ}
theorem poly_add' : poly (a+b) z = poly a z+poly b z := rfl
theorem poly_mul' : poly (a*b) z = poly a z*poly b z := rfl
theorem poly_sub' : poly (a-b) z = poly a z-poly b z := by simp [poly,ev_sub]
theorem poly_entry {k : Key r} : poly (entry k) z = C (realEntry k z) := by
  obtain ⟨c,_|i⟩ := k <;> simp [poly,entry,realEntry,Term.ev,C_add]
theorem poly_weighted {k : Key r} : poly (entry k*a) z = realEntry k z • poly a z := by
  rw [poly_mul',poly_entry,smul_eq_C_mul]
theorem mem_add (ha : poly a z∈V) (hb : poly b z∈V) : poly (a+b) z∈V := by rw [poly_add'];exact V.add_mem ha hb
theorem mem_weighted (k : Key r) (ha : poly a z∈V) : poly (entry k*a) z∈V := by rw [poly_weighted];exact V.smul_mem _ ha
theorem deg_add {n : ℕ} (ha : (poly a z).natDegree ≤ n) (hb : (poly b z).natDegree ≤ n) : (poly (a+b) z).natDegree ≤ n := by rw [poly_add'];exact (natDegree_add_le ..).trans (max_le ha hb)
theorem deg_sub {n : ℕ} (ha : (poly a z).natDegree ≤ n) (hb : (poly b z).natDegree ≤ n) : (poly (a-b) z).natDegree ≤ n := by rw [poly_sub'];exact (natDegree_sub_le ..).trans (max_le ha hb)
theorem deg_weighted (k : Key r) {n : ℕ} (ha : (poly a z).natDegree ≤ n) : (poly (entry k*a) z).natDegree ≤ n := by rw [poly_weighted];exact (natDegree_smul_le ..).trans ha
theorem deg_mul {i j : ℕ} (ha : (poly a z).natDegree ≤ i) (hb : (poly b z).natDegree ≤ j) : (poly (a*b) z).natDegree ≤ i+j := by rw [poly_mul'];exact (natDegree_mul_le ..).trans (Nat.add_le_add ha hb)
theorem deg_repeated (A B U W U' W' : Term (r+1)) (z : E r) {i j k l N : ℕ}
    (hA : (poly A z).natDegree ≤ i) (hB : (poly B z).natDegree ≤ j)
    (hU : (poly U z).natDegree ≤ k) (hU' : (poly U' z).natDegree ≤ k)
    (hW : (poly W z).natDegree ≤ l) (hW' : (poly W' z).natDegree ≤ l)
    (h1 : i+l ≤ N) (h2 : j+k ≤ N) (h3 : k+l ≤ N) :
    (poly ((A+U)*(B+W)-(A+U')*(B+W')) z).natDegree ≤ N := by
  have he : poly ((A+U)*(B+W)-(A+U')*(B+W')) z = poly (A*(W-W')+B*(U-U')+(U*W-U'*W')) z := by
    simp only [poly_add',poly_mul',poly_sub']; ring
  rw [he]
  exact deg_add (deg_add ((deg_mul hA (deg_sub hW hW')).trans h1) ((deg_mul hB (deg_sub hU hU')).trans h2)) (deg_sub ((deg_mul hU hW).trans h3) ((deg_mul hU' hW').trans h3))
#print axioms deg_repeated
end
end MF25.PrefixFreedom
