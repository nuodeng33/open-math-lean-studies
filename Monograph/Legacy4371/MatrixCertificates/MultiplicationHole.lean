module

public import MatrixCertificates.MultiplicationDichotomy
public import Mathlib.Topology.Instances.Rat

@[expose] public section

/-! Exact alternative for the remaining real coverage question. A negative
resolution of density is equivalent to one *rational* open cube outside
all six-gate, exactly-degree-32 outputs. Excluding a single polynomial
without controlling a neighborhood does not satisfy this criterion. -/
namespace MultiplicationBudget

def RationalHole (d : ℕ) : Prop :=
  ∃ (v : Fin (d+1) → ℚ) (r : ℚ), v (Fin.last d) ≠ 0 ∧ 0 < r ∧
    ∀ w ∈ Upper.coefficientOutputs d, ∃ i, (r : ℝ) ≤ |(v i : ℝ) - w i|

theorem not_dense_iff_rational_hole (d : ℕ) : ¬ SixDenseAt d ↔ RationalHole d := by
  classical
  constructor
  · intro hn
    unfold SixDenseAt at hn
    push Not at hn
    obtain ⟨y,hy,hout⟩ := hn
    rw [Metric.mem_closure_iff] at hout
    push Not at hout
    obtain ⟨ε,hε,separate⟩ := hout
    let b := min ε |y (Fin.last d)| / 4
    have hb : 0 < b := by
      dsimp [b]; exact div_pos (lt_min hε (abs_pos.mpr hy)) (by norm_num)
    have be : 4*b ≤ ε := by dsimp [b]; linarith [min_le_left ε |y (Fin.last d)|]
    have bylast : 4*b ≤ |y (Fin.last d)| := by dsimp [b]; linarith [min_le_right ε |y (Fin.last d)|]
    choose v hlow hhigh using fun i : Fin (d+1) =>
      exists_rat_btwn (show y i-b < y i+b by linarith)
    have near (i) : |y i - (v i :ℝ)| < b := abs_lt.mpr ⟨by linarith [hhigh i],by linarith [hlow i]⟩
    obtain ⟨r,hr,hrb⟩ := exists_rat_btwn hb
    refine ⟨v,r,?_,by exact_mod_cast hr,?_⟩
    · intro eq
      have h := near (Fin.last d)
      rw [eq,Rat.cast_zero,sub_zero] at h
      linarith
    · intro w hw
      have hs := separate w hw
      by_contra! allsmall
      apply (not_lt_of_ge hs)
      apply (dist_pi_lt_iff hε).2
      intro i
      rw [Real.dist_eq]
      calc |y i-w i| ≤ |y i - (v i : ℝ)| + |(v i : ℝ) - w i| := abs_sub_le ..
           _ < ε := by linarith [near i, allsmall i]
  · rintro ⟨v,r,hv,hr,separate⟩ dense
    have h := dense (fun i => (v i : ℝ)) (by exact_mod_cast hv)
    obtain ⟨w,hw,hd⟩ := Metric.mem_closure_iff.mp h r (by exact_mod_cast hr)
    obtain ⟨i,hbad⟩ := separate w hw
    have small := (dist_pi_lt_iff (by exact_mod_cast hr)).1 hd i
    rw [Real.dist_eq] at small
    exact (not_lt_of_ge hbad) small

theorem dSix_eq_thirty_iff_rational_hole : dSix = 30 ↔ RationalHole 32 := by
  rw [← not_dense_iff_rational_hole, ← dSix_eq_thirty_two_iff]
  rcases dSix_eq_thirty_or_thirty_two with h|h <;> omega

#print axioms dSix_eq_thirty_iff_rational_hole
end MultiplicationBudget
