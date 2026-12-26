module

public import ABCCommon.Programs

/-! MEAN-PAIR §1. The two alternatives are polynomial short-remainder conditions, with no centering assumption. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

def First (M D : ℝ[X]) := ∃ A : ℝ[X], A.natDegree ≤ 4 ∧ (M-D*A).natDegree ≤ 10

def Second (M D : ℝ[X]) := ∃ S L : ℝ[X], S.Monic ∧ S.natDegree = 8 ∧
    L.Monic ∧ L.natDegree = 4 ∧ (M-S^2).natDegree ≤ 6 ∧ (D-S*L).natDegree ≤ 6

def thin (b : ℝ) : Space ℝ where
  carrier := {p | p.natDegree ≤ 8 ∧ p.coeff 7 = 2*b*p.coeff 8}
  zero_mem' := by simp
  add_mem' := by
    rintro p q ⟨hp,hp'⟩ ⟨hq,hq'⟩
    refine ⟨(natDegree_add_le ..).trans (max_le hp hq),?_⟩
    rw [coeff_add,hp',hq',coeff_add,mul_add]
  smul_mem' := by
    rintro c p ⟨hp,hp'⟩
    refine ⟨(natDegree_smul_le ..).trans hp,?_⟩
    rw [smul_eq_C_mul,coeff_C_mul,coeff_C_mul,hp'];ring

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma thin_iff : p ∈ thin b ↔ p.natDegree ≤ 8 ∧ p.coeff 7 = 2*b*p.coeff 8 := Iff.rfl

lemma six_thin (b : ℝ) (hp : p.natDegree ≤ 6) : p ∈ thin b := by
  apply thin_iff.mpr
  refine ⟨by omega,?_⟩
  rw [coeff_eq_zero_of_natDegree_lt (show p.natDegree < 7 by omega),
    coeff_eq_zero_of_natDegree_lt (show p.natDegree < 8 by omega),mul_zero]

lemma E₂_thin (b : ℝ) : E₂ b ≤ thin b :=
  fun _ hp => six_thin _ ((E₂_cap b _ hp).trans (by decide))

lemma Tower.head_mem (t : Tower V b H) : H ∈ V := by rw [t.eq];exact newRow _ _

lemma Tower.E₂_le (t : Tower V b H) : E₂ b ≤ V := by rw [t.eq];exact le_sup_left

lemma Tower.thin (t : Tower V b H) : V ≤ ABCCommon.thin b := by
  rw [t.eq]
  apply extendRow _ (E₂_thin _)
  refine thin_iff.mpr ⟨t.degree.le,?_⟩
  have he := t.tilt
  rw [nextCoeff_of_natDegree_pos (by rw [t.degree];decide),t.degree] at he
  rw [top_eight t.monic t.degree,mul_one]
  exact he

lemma thin_lower (t : Tower V b H) (hp : p ∈ thin b) :
    (p - p.coeff 8 • H).natDegree ≤ 6 := by
  have h := thin_iff.mp hp
  have hH := thin_iff.mp (t.thin t.head_mem)
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_sub,smul_eq_C_mul,coeff_C_mul]
  by_cases he : i ≤ 8
  · interval_cases i
    · rw [h.2,hH.2,top_eight t.monic t.degree];ring
    rw [top_eight t.monic t.degree];ring
  rw [coeff_eq_zero_of_natDegree_lt (h.1.trans_lt (by omega : 8 < i)),
    coeff_eq_zero_of_natDegree_lt (t.degree.trans_lt (by omega : 8 < i))]
  ring

end
end MultiplicationBudget.ABCCommon
