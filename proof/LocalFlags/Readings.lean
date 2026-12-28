module

public import LocalFlags.Residue

@[expose] public section
namespace MultiplicationBudget.LocalFlags
open CutRanks Variations Specialization ProjectiveSections Submodule Polynomial
noncomputable section

open IsLocalRing

variable {K L : Type} [Field K] [Field L] {B : ValuationSubring K} {f : K[X]}
  {D : Finset ℕ} {V : Space K} {v : ℕ → K[X]}

def Fits (D : Finset ℕ) (w : D → ℕ → L) (p : L[X]) (j : ℕ) : Prop :=
  p.coeff j = ∑ i : D, p.coeff i.val * w i j

def rows (h : Table B V D v) (i : D) (j : ℕ) :=
  red B ((v i.val).coeff j) (h.integral i.val i.property j)

lemma rows_low (h : Table B V D v) (i : D) (j : ℕ) (lt : i.val < j) :
    rows h i j = 0 := (red_zero _).mpr (h.smaller _ i.property _ lt)

lemma visible (h : Table B V D v) (inc : IntegralCoeffs B f) :
    IntegralCoeffs B (assemble D v f.coeff) := by
  intro j
  rw [assemble,finsetSum_coeff]
  exact B.toSubring.sum_mem fun i hi => (h.integral i hi).scale (inc i) j

lemma read_assemble (h : Table B V D v) (inc : IntegralCoeffs B f) (j : ℕ) :
    red B ((assemble D v f.coeff).coeff j) (visible h inc j) =
      ∑ i : D, (reducePoly inc).coeff i.val * rows h i j := by
  let x : D → B := fun i => ⟨f.coeff i.val,inc _⟩
  let y : D → B := fun i => ⟨(v i.val).coeff j,h.integral _ i.property _⟩
  have eq : (⟨(assemble D v f.coeff).coeff j,visible h inc j⟩:B) = ∑ i : D, x i*y i := by
    apply Subtype.ext
    change (assemble D v f.coeff).coeff j = B.toSubring.subtype (∑ i : D, x i*y i)
    rw [map_sum,assemble,finsetSum_coeff,Finset.sum_subtype D (p := fun j => j ∈ D)
      (fun _ => Iff.rfl)]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_eq_C_mul,coeff_C_mul]
    rfl
  rw [red,eq,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_mul,coeff_reduce]
  rfl

lemma old_fits (h : Table B V D v) (inc : IntegralCoeffs B f) (mem : f ∈ V) (j : ℕ) :
    Fits D (rows h) (reducePoly inc) j := by
  rw [Fits,coeff_reduce,←read_assemble]
  exact red_eq_of_eq _ _ (by rw [h.recover mem])

end
end MultiplicationBudget.LocalFlags
