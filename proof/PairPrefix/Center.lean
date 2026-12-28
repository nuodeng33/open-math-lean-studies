module

public import PairPrefix.Head

/-! PAIR-CHARTS. Exact top and penultimate rows of moving real readouts. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

def unit (n : ℕ) (P : ℝ[X]) := (P.coeff n)⁻¹ • P

def drift (n : ℕ) (P : ℝ[X]) := -((P.coeff n)⁻¹*P.coeff (n-1) / n)

def normal (n : ℕ) (P : ℝ[X]) := taylor (drift n P) (unit n P)

lemma unit_top (hd : P.natDegree ≤ n) (hn : P.coeff n ≠ 0) :
    (unit n P).Monic ∧ (unit n P).natDegree = n := by
  have he : P.natDegree = n := le_antisymm hd (le_natDegree_of_ne_zero hn)
  have de := (natDegree_smul P (inv_ne_zero hn)).trans he
  refine ⟨?_,de⟩
  rw [Monic.def,← coeff_natDegree,unit,de,smul_eq_C_mul,coeff_C_mul,inv_mul_cancel₀ hn]

lemma next_shift (h : F.natDegree = k+1) (b : ℝ) :
    (taylor b F).coeff k = F.coeff k + (↑k+1)*F.coeff (k+1)*b := by
  have hu : hasseDeriv k F = C (F.coeff k)+C ((↑k+1)*F.coeff (k+1))*X := by
    ext i
    rw [hasseDeriv_coeff,coeff_add,coeff_C,coeff_C_mul,coeff_X]
    by_cases h₀ : i = 0
    · simp [h₀]
    by_cases h₁ : i = 1
    · subst i
      rw [add_comm 1 k,← Nat.choose_symm (show k ≤ k+1 by omega),show k+1-k=1 by omega]
      simp
    rw [coeff_eq_zero_of_natDegree_lt (show F.natDegree < i+k by omega)]
    simp [h₀,h₁]
  simp [taylor_coeff,hu]

lemma unit_shift (h : 0 < n) (hd : F.natDegree = n) (hm : F.Monic) :
    Head n (taylor (-(F.nextCoeff / n)) F) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [Nat.succ_eq_add_one] at hd ⊢
  refine ⟨?_,(natDegree_taylor ..).trans hd,?_⟩
  · rw [Monic.def,leadingCoeff_taylor]
    exact hm
  have ht := hm.coeff_natDegree
  rw [hd] at ht
  have hn : ((k:ℝ)+1) ≠ 0 := by positivity
  rw [Nat.add_sub_cancel,next_shift hd,ht,nextCoeff_of_natDegree_pos (by omega),hd,
    Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
  field_simp
  ring

lemma drift_eq (h : 0 < n) (hd : P.natDegree ≤ n) (hn : P.coeff n ≠ 0) :
    drift n P = -((unit n P).nextCoeff / n) := by
  have hd' := (unit_top hd hn).2
  rw [nextCoeff_of_natDegree_pos (h.trans_eq hd'.symm),hd',unit,smul_eq_C_mul,coeff_C_mul]
  rfl

theorem normal_head (h : 0 < n) (hd : P.natDegree ≤ n) (hn : P.coeff n ≠ 0) :
    Head n (normal n P) := by
  rw [normal,drift_eq h hd hn]
  exact unit_shift h (unit_top hd hn).2 (unit_top hd hn).1

end
end MultiplicationBudget.PairPrefix
