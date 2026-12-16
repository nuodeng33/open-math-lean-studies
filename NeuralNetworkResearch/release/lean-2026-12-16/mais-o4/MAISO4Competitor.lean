import MAISO4Localization
import MAISO4ScaleLimits

/-! # Exact feasible paths through the antipodal endpoint -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

variable {q a u r : ℝ}

theorem triple_cost (hq : 0 ≤ q) (hu : q ≤ 1) (W : W3) (b : X3)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    tiedRisk (1-q) W b =
      L q (G W i i) (G W i j) (G W i k) (b i)+
      L q (G W j j) (G W i j) (G W j k) (b j)+
      L q (G W k k) (G W i k) (G W j k) (b k) := by
  have he (f : Fin 3 → ℝ) : (∑ l, f l) = f i + f j + f k := by
    rw [Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> first | contradiction | simp <;> ring
  rw [tied_total,he,row_L hq hu W b i j k ij ik jk,row_L hq hu W b j i k ij.symm jk ik,
    row_L hq hu W b k i j ik.symm jk.symm ij,G_symm W j i,G_symm W k i,G_symm W k j]

def trial (a u r : ℝ) : W3 :=
   !![Real.sqrt (a*(1-r^2)), -Real.sqrt (a*(1-r^2)), 0;
      -Real.sqrt a*r, -Real.sqrt a*r, Real.sqrt u]

def nose (a u r : ℝ) := -Real.sqrt a * r * Real.sqrt u

theorem trial_gram (ha : 0 ≤ a) (hu : 0 ≤ u) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    G (trial a u r) = !![a,-a*(1-2*r^2),nose a u r;
      -a*(1-2*r^2),a,nose a u r; nose a u r,nose a u r,u] := by
  have h₁ := Real.sq_sqrt ha
  have h₂ := Real.sq_sqrt hu
  have h₃ := Real.sq_sqrt (mul_nonneg ha (show 0 ≤ 1-r^2 by nlinarith))
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [G,trial,nose,Matrix.mul_apply,Fin.sum_univ_two] <;>
      linarith only [h₃,h₂,congrArg (fun x => x*r^2) h₁]

theorem trial_cap (ha : 0 ≤ a) (hu : 0 ≤ u) (hr : 0 ≤ r) (hr' : r ≤ 1/2) :
    gramCap (trial a u r) (1-2*r^2) := by
  have h₀ : r ≤ 1-2*r^2 := by nlinarith
  have h₁ : |-a*(1-2*r^2)| ≤ (1-2*r^2)*Real.sqrt a*Real.sqrt a := by
    rw [mul_assoc,Real.mul_self_sqrt ha,abs_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) (hr.trans h₀))]
    exact le_of_eq (by ring)
  have h₂ : |nose a u r| ≤ (1-2*r^2)*Real.sqrt a*Real.sqrt u := by
    have hn : nose a u r = -(r*Real.sqrt a*Real.sqrt u) := by unfold nose;ring
    rw [hn,abs_neg,abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₀ (by positivity)) (by positivity)
  have h₃ : |nose a u r| ≤ (1-2*r^2)*Real.sqrt u*Real.sqrt a := by
    rw [mul_right_comm]
    exact h₂
  intro i j hij
  change |G (trial a u r) i j| ≤ _ * Real.sqrt (G (trial a u r) i i) *
    Real.sqrt (G (trial a u r) j j)
  rw [trial_gram ha hu hr hr']
  fin_cases i <;> fin_cases j <;> first | contradiction | exact h₁ | exact h₂ | exact h₃

theorem competitor (hq : 0 ≤ q) (h : q ≤ 1) (ha : 0 ≤ a) (hu : 0 ≤ u)
    (hr : 0 ≤ r) (hr' : r ≤ 1/2) (b d : ℝ) :
    P q (1-2*r^2) ≤ 2*L q a (-a*(1-2*r^2)) (nose a u r) b +
      L q u (nose a u r) (nose a u r) d := by
  refine (cap_lower (S:=1-q) (trial_cap ha hu hr hr') ![b,b,d]).trans ?_
  rw [triple_cost hq h _ _ 0 1 2 (by decide) (by decide) (by decide),trial_gram ha hu hr hr']
  simp
  linarith

#print axioms competitor

end
end MAIS.O4.Endpoint
