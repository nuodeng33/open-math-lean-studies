module

public import MeanPair.SecondClosure
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! MEAN-PAIR. Ordinary coordinate vectors, their endpoint coefficients and normalization before taking closure. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Metric Set
noncomputable section

abbrev Row (n : ℕ) := Fin (n+1) → ℝ

def rebuild (n : ℕ) (x : Row n) := ∑ i : Fin (n+1), C (x i) * X^i.val

def unitize (n : ℕ) (x : Row n) := C (x (Fin.last n))⁻¹ * rebuild n x

def Regular (x : Grid) := x.1 (Fin.last 16) ≠ 0 ∧ x.2 (Fin.last 12) ≠ 0

def monicM (x : Grid) := unitize 16 x.1
def monicD (x : Grid) := unitize 12 x.2

def rRow (x : Grid) := resR (monicM x) (monicD x)
def bRow (x : Grid) := resB (monicM x)
def cRow (x : Grid) := resC (monicM x) (monicD x)

def cost (x : Grid) := min |rRow x| (max |bRow x| |cRow x|)

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

lemma rebuild_co (n : ℕ) (x : Row n) (i : Fin (n+1)) :
    (rebuild n x).coeff i = x i := by
  simp only [rebuild,finsetSum_coeff,coeff_C_mul,coeff_X_pow,Fin.val_inj]
  simp

lemma rebuild_zero (n : ℕ) (x : Row n) (h : n < i) : (rebuild n x).coeff i = 0 := by
  rw [rebuild,finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_C_mul,coeff_X_pow,ite_eq_right (by omega),mul_zero]

lemma rebuild_vec (h : p.natDegree ≤ n) : rebuild n (vec n p) = p := by
  ext i
  by_cases hi : i < n+1
  · exact rebuild_co _ _ ⟨i,hi⟩
  rw [rebuild_zero _ _ (by omega),coeff_eq_zero_of_natDegree_lt (by omega : p.natDegree < i)]

lemma unitize_top (x : Row n) (h : x (Fin.last n) ≠ 0) : Top n (unitize n x) := by
  refine ⟨(natDegree_C_mul_le ..).trans (natDegree_le_iff_coeff_eq_zero.mpr ?_),?_⟩
  · exact fun _ hi => rebuild_zero n x hi
  rw [unitize,coeff_C_mul,show (rebuild n x).coeff n = x (Fin.last n) from rebuild_co n x (Fin.last n),inv_mul_cancel₀ h]

lemma unitize_original (h : Top n p) : unitize n (vec n p) = p := by
  rw [unitize,rebuild_vec h.cap]
  change C (p.coeff n)⁻¹*p = p
  rw [h.coeff,inv_one,map_one,one_mul]

lemma point_regular (hm : Top 16 M) (hd : Top 12 D) : Regular (point M D) :=
  ⟨hm.coeff.trans_ne one_ne_zero,hd.coeff.trans_ne one_ne_zero⟩

lemma point_rows (hm : Top 16 M) (hd : Top 12 D) :
    rRow (point M D) = resR M D ∧ bRow (point M D) = resB M ∧ cRow (point M D) = resC M D := by
  simp [rRow,bRow,cRow,monicM,monicD,point,unitize_original hm,unitize_original hd]

end
end MultiplicationBudget.MeanPair
