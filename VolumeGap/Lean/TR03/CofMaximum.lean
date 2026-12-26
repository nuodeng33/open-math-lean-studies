module

public import TR03.CofCompact
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Cof
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Sq ι} {C : Finset ι} {r : ℕ}
  {i : ι}

open scoped Matrix.Norms.L2Operator

def Bound (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) (t : ℝ) : Prop :=
  ∀ P : Sq ι, Projection P → P.trace = (d:ℝ)+1 →
    ∀ v : ι → ℝ, total d P v ≤ t * layer (d+1) P * normSq v

theorem reduce_ball {P : Sq ι} {v : ι → ℝ} {d : ℕ} {b : ℝ}
    (h : ∀ x, normSq x ≤ 1 → total d P x ≤ b) : total d P v ≤ b * normSq v := by
  by_cases hn : normSq v = 0
  · have hv : v = 0 := dotProduct_self_eq_zero.mp ((norm_dot v).symm.trans hn)
    rw [hn,hv]
    simp [total,form]
  have hp := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hn)
  let a := (Real.sqrt (normSq v))⁻¹
  have he : a^2 = (normSq v)⁻¹ := by unfold a; rw [inv_pow,Real.sq_sqrt hp.le]
  have hu : normSq (a • v) = 1 := by
    simp only [normSq,Pi.smul_apply,smul_eq_mul,mul_pow,← mul_sum]
    rw [he]; exact inv_mul_cancel₀ hp.ne'
  have ht := h _ hu.le
  rw [total_scale,he,inv_mul_le_iff₀ hp,mul_comm] at ht
  exact ht

set_option maxHeartbeats 550000 in
theorem maximum {d : ℕ} {b : ℝ} (hb : 0 < b) (h : ¬Bound ι d b) :
    ∃ (P : Sq ι) (v : ι → ℝ) (t : ℝ), Projection P ∧ P.trace = (d:ℝ)+1 ∧
      b < t ∧ normSq v = 1 ∧ total d P v = t * layer (d+1) P ∧ Bound ι d t := by
  classical
  unfold Bound at h
  push Not at h
  obtain ⟨A,hA,ha,x,hx⟩ := h
  let f (p : Sq ι × (ι → ℝ)) := total d p.1 p.2 / layer (d+1) p.1
  let S := (allP ι (d+1)) ×ˢ (ball ι)
  have hs : S.Nonempty := by
    exact ⟨(A,0),⟨hA,by simpa using ha⟩,show normSq (0 : ι → ℝ) ≤ 1 by simp [normSq]⟩
  have hc : ContinuousOn f S :=
    (total_cont ι d).continuousOn.div ((mass_cont ι _).comp continuous_fst).continuousOn
      (fun p hp => (mass_positive hp.1.1 hp.1.2).ne')
  obtain ⟨⟨P,v⟩,hm,hmax⟩ := ((compact_proj ι (d+1)).prod (compact_ball ι)).exists_isMaxOn hs hc
  let t := f (P,v)
  have ht : Bound ι d t := by
    intro B hB ht' y
    refine reduce_ball (v := y) (d := d) (P := B) (b := t*layer (d+1) B) fun u hu => ?_
    have hT : B.trace = ((d+1 : ℕ):ℝ) := by simpa using ht'
    have hh : f (B,u) ≤ f (P,v) := hmax (show (B,u) ∈ S from ⟨⟨hB,hT⟩,hu⟩)
    change total d B u / layer (d+1) B ≤ t at hh
    exact (div_le_iff₀ (mass_positive hB hT)).mp hh
  have hp : b < t := by
    by_contra! he
    have hP := mass_positive (r := d+1) hA (by simpa using ha)
    exact hx.not_ge ((ht _ hA ha x).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right he hP.le) (norm_nonneg _)))
  have hP : Projection P := hm.1.1
  have hT : P.trace = ((d+1:ℕ):ℝ) := hm.1.2
  have he := mass_positive hP hT
  have hv : total d P v = t * layer (d+1) P := (div_mul_cancel₀ _ he.ne').symm
  have hT' : P.trace = (d:ℝ)+1 := by simpa using hT
  have hn : normSq v = 1 := by
    refine le_antisymm hm.2 (le_of_mul_le_mul_left ?_ (mul_pos (hb.trans hp) he))
    rw [mul_one]
    exact hv.ge.trans (ht P hP hT' v)
  exact ⟨P,v,t,hP,hT',hp,hn,hv,ht⟩

end TR03.Cof
