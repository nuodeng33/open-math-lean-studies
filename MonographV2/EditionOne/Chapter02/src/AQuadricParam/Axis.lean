module

public import AQuadricParam.Pencil
public import AQuadricAxis.Sample

/-! The affine axis elimination polynomials commute with arbitrary ring
homomorphisms. Fixed outer resultant tests have a proved degree bound. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricParam
open Polynomial AResultant AResultant.Generic
open scoped Classical
noncomputable section

attribute [local simp] map_ofNat

variable {R S : Type*} [CommRing R] [CommRing S]

def rawUF (p : Pencil R) : R[X][X] := ofFn 3 ![p.b,0,C p.κ]
def rawUG (p : Pencil R) : R[X][X] :=
  ofFn 3 ![p.c.derivative*p.a₁,p.c.derivative*p.J+p.a₀.derivative,p.b.derivative]
def rawWF (p : Pencil R) : R[X][X] := ofFn 3 ![p.a₁,2*p.a₂,C p.axis]
def rawWG (p : Pencil R) : R[X][X] :=
  ofFn 4 ![p.c.derivative*p.b,p.c.derivative*p.J+p.a₀.derivative,
    C p.mixed*p.c.derivative+p.a₁.derivative,p.a₂.derivative]

def rawUR (p : Pencil R) : R[X] := resultant (rawUF p) (rawUG p) 2 2
def rawWR (p : Pencil R) : R[X] := resultant (rawWF p) (rawWG p) 2 3

theorem map_rawUF (φ : R →+* S) (p : Pencil R) :
    (rawUF p).map (Polynomial.mapRingHom φ) = rawUF (mapPencil φ p) := by
  unfold rawUF mapPencil
  dsimp only
  rw [map_ofFn_param]
  congr 1
  funext i
  fin_cases i <;> simp

theorem map_rawUG (φ : R →+* S) (p : Pencil R) :
    (rawUG p).map (Polynomial.mapRingHom φ) = rawUG (mapPencil φ p) := by
  unfold rawUG mapPencil
  dsimp only
  rw [map_ofFn_param]
  congr 1
  funext i
  fin_cases i <;> simp

theorem map_rawWF (φ : R →+* S) (p : Pencil R) :
    (rawWF p).map (Polynomial.mapRingHom φ) = rawWF (mapPencil φ p) := by
  unfold rawWF mapPencil
  dsimp only
  rw [map_ofFn_param]
  congr 1
  funext i
  fin_cases i <;> simp

theorem map_rawWG (φ : R →+* S) (p : Pencil R) :
    (rawWG p).map (Polynomial.mapRingHom φ) = rawWG (mapPencil φ p) := by
  unfold rawWG mapPencil
  dsimp only
  rw [map_ofFn_param]
  congr 1
  funext i
  fin_cases i <;> simp

theorem map_rawUR (φ : R →+* S) (p : Pencil R) :
    (rawUR p).map φ = rawUR (mapPencil φ p) := by
  unfold rawUR
  change Polynomial.mapRingHom φ (resultant (rawUF p) (rawUG p) 2 2) = _
  rw [←resultant_map_map,map_rawUF,map_rawUG]

theorem map_rawWR (φ : R →+* S) (p : Pencil R) :
    (rawWR p).map φ = rawWR (mapPencil φ p) := by
  unfold rawWR
  change Polynomial.mapRingHom φ (resultant (rawWF p) (rawWG p) 2 3) = _
  rw [←resultant_map_map,map_rawWF,map_rawWG]

theorem resultant_degree_uniform (f g : R[X][X]) (m n d : ℕ)
    (hf : ∀ i, (f.coeff i).natDegree ≤ d) (hg : ∀ i, (g.coeff i).natDegree ≤ d) :
    (resultant f g m n).natDegree ≤ (m+n)*d := by
  unfold resultant
  apply AResultant.weighted_degree _ (fun _ => 0) (fun _ => d)
  · simp
  intro i j _
  induction j using Fin.addCases
  · rw [sylvester, Matrix.of_apply,Fin.addCases_left]
    split_ifs <;> simp [hg]
  · rw [sylvester, Matrix.of_apply,Fin.addCases_right]
    split_ifs <;> simp [hf]

private theorem derivative_bound (f : R[X]) {j : ℕ} (h : f.natDegree ≤ j+1) :
    f.derivative.natDegree ≤ j := (natDegree_derivative_le _).trans (by omega)

theorem rawUF_coeff_degree (p : Pencil R) (h : p.Bounds) (i : ℕ) :
    ((rawUF p).coeff i).natDegree ≤ 4 := by
  unfold rawUF
  by_cases hi : i < 3
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
    interval_cases i
    · exact h.b.trans (by decide)
    · simp
    · simp
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)]
    simp

theorem rawUG_coeff_degree (p : Pencil R) (h : p.Bounds) (i : ℕ) :
    ((rawUG p).coeff i).natDegree ≤ 4 := by
  have hc : p.c.derivative.natDegree ≤ 1 := derivative_bound _ (by rw [h.c])
  unfold rawUG
  by_cases hi : i < 3
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
    interval_cases i
    · exact natDegree_mul_le.trans (Nat.add_le_add hc h.a₁)
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · exact natDegree_mul_le.trans ((Nat.add_le_add hc h.J).trans (by decide))
      · exact (derivative_bound _ h.a₀).trans (by decide)
    · exact (derivative_bound _ h.b).trans (by decide)
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)]
    simp

theorem rawWF_coeff_degree (p : Pencil R) (h : p.Bounds) (i : ℕ) :
    ((rawWF p).coeff i).natDegree ≤ 4 := by
  unfold rawWF
  by_cases hi : i < 3
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
    interval_cases i
    · exact h.a₁.trans (by decide)
    · change (2*p.a₂).natDegree ≤ 4
      rw [two_mul]
      exact (natDegree_add_le _ _).trans (max_le (h.a₂.trans (by decide)) (h.a₂.trans (by decide)))
    · simp
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)]
    simp

theorem rawWG_coeff_degree (p : Pencil R) (h : p.Bounds) (i : ℕ) :
    ((rawWG p).coeff i).natDegree ≤ 4 := by
  have hc : p.c.derivative.natDegree ≤ 1 := derivative_bound _ (by rw [h.c])
  unfold rawWG
  by_cases hi : i < 4
  · rw [ofFn_coeff_eq_val_of_lt _ hi]
    interval_cases i
    · exact natDegree_mul_le.trans (Nat.add_le_add hc h.b)
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · exact natDegree_mul_le.trans ((Nat.add_le_add hc h.J).trans (by decide))
      · exact (derivative_bound _ h.a₀).trans (by decide)
    · apply (natDegree_add_le _ _).trans
      apply max_le
      · exact (natDegree_C_mul_le _ _).trans (hc.trans (by decide))
      · exact (derivative_bound _ h.a₁).trans (by decide)
    · exact (derivative_bound _ h.a₂).trans (by decide)
  · rw [ofFn_coeff_eq_zero_of_ge _ (by omega)]
    simp

theorem rawUR_degree (p : Pencil R) (h : p.Bounds) : (rawUR p).natDegree ≤ 16 :=
  resultant_degree_uniform _ _ 2 2 4 (rawUF_coeff_degree p h) (rawUG_coeff_degree p h)

theorem rawWR_degree (p : Pencil R) (h : p.Bounds) : (rawWR p).natDegree ≤ 20 :=
  resultant_degree_uniform _ _ 2 3 4 (rawWF_coeff_degree p h) (rawWG_coeff_degree p h)

/-- This scalar belongs to the parameter ring, not a field of fractions.
The degree-padding on the right is harmless on the chart where c has degree two. -/
def axisGoodProduct (p : Pencil R) : R :=
  resultant p.c (rawUR p) 2 16 * resultant p.c (rawWR p) 2 20

theorem map_axisGoodProduct (φ : R →+* S) (p : Pencil R) :
    φ (axisGoodProduct p) = axisGoodProduct (mapPencil φ p) := by
  unfold axisGoodProduct
  rw [map_mul,←resultant_map_map,←resultant_map_map,map_rawUR,map_rawWR]
  rfl

end
end MultiplicationBudget.AQuadricParam
