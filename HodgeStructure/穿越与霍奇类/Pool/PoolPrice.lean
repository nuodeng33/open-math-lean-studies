import PoolStrict

open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open TiltChoice
variable {H : Matrix ι ι ℝ}

omit [DecidableEq ι]

theorem scaled_cost (H : Matrix ι ι ℝ) (t : ℝ) (z : ι → ℝ) :
    cost H (t • z) = t^2 * cost H z := by
  simp only [cost,mulVec_smul,dotProduct_smul,smul_dotProduct,smul_eq_mul]
  ring

theorem bounded_price {b : ℝ} (hb : ∀ z : ι → ℤ, z ≠ 0 → b ≤ cost H (castVec z))
    (z : ι → ℤ) : 0 ≤ cost H (castVec z) := by
  by_cases ht : z = 0
  · simp [ht,castVec,cost,dotProduct]
  by_contra! h
  obtain ⟨n,hn⟩ := exists_nat_gt (1 + |b| / (-cost H (castVec z)))
  have hp : 1 ≤ (n : ℝ) := by
    have ha := div_nonneg (abs_nonneg b) (neg_pos.mpr h).le
    linarith
  have hv : (n : ℤ) • z ≠ 0 := by
    have he : (n : ℤ) ≠ 0 := by exact_mod_cast (show (n:ℝ) ≠ 0 by linarith)
    exact smul_ne_zero he ht
  have he := hb _ hv
  have ec : castVec ((n : ℤ) • z) = (n:ℝ) • castVec z := by
    ext i; simp [castVec]
  rw [ec,scaled_cost] at he
  have hq : |b| < (n:ℝ)^2 * (-cost H (castVec z)) :=
    (div_lt_iff₀ (neg_pos.mpr h)).mp (by nlinarith)
  linarith [neg_le_abs b]

theorem common_denom (w : ι → ℚ) :
    ∃ (a : ℝ) (z : ι → ℤ), 0 < a ∧ castVec z = a • (fun i => (w i : ℝ)) := by
  classical
  let d := fun i => (w i).den
  let p := ∏ i, d i
  refine ⟨(p:ℝ), fun i => (w i).num * (∏ j ∈ Finset.univ.erase i, d j : ℕ),?_,?_⟩
  · exact_mod_cast (show 0 < p from Finset.prod_pos (fun i _ => (w i).den_pos))
  ext i
  have hi : (w i:ℝ) * (d i : ℝ) = ((w i).num : ℝ) := by
    unfold d
    exact_mod_cast (w i).mul_den_eq_num
  simp only [castVec,Int.cast_mul,Int.cast_natCast,Pi.smul_apply,smul_eq_mul]
  rw [show p = d i * ∏ j ∈ Finset.univ.erase i,d j from
     (Finset.mul_prod_erase _ d (mem_univ i)).symm,Nat.cast_mul,← hi]
  ring

theorem real_price (hd : ∀ z : ι → ℤ, 0 ≤ cost H (castVec z)) (x : ι → ℝ) :
    0 ≤ cost H x := by
  have hc : Continuous (cost H) := by
    unfold cost Matrix.mulVec dotProduct
    fun_prop
  have hr : DenseRange (fun w : ι → ℚ => fun i => (w i : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  apply hr.induction_on x (p := fun y => 0 ≤ cost H y) (isClosed_le continuous_const hc)
  intro w
  obtain ⟨a,z,hp,he⟩ := common_denom w
  have hf := hd z
  rw [he,scaled_cost] at hf
  exact nonneg_of_mul_nonneg_right hf (by positivity)

end
end TestCost
