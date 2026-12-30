import KSFinalShortEven

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}

open KSFinal.Forms KSClifford KSClifford.System Background
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
variable {I : Type} {K : I → IntermediateField ℚ ℝ}

theorem reverse_anti (J : Adjoint ℚ QMat) (t e : QMat)
    (ht : J.ρ t=t) (he : J.ρ e= -e) : J.ρ ∈ blind ℚ t e := by
  intro x ht' he'
  have ha := congrArg J.ρ ht'
  have hb := congrArg J.ρ he'
  rw [J.reverse,J.reverse,ht] at ha
  rw [J.reverse,map_neg,J.reverse,he,mul_neg,neg_mul,neg_neg] at hb
  refine ⟨ha.symm,hb.symm,?_⟩
  rw [J.reverse,ht,ha]

theorem trace_odd_unit {e x : QMat} (he : IsUnit e) (h : e*x= -(x*e)) :
    tr ℚ KSFull.C x = 0 := by
  obtain ⟨u,rfl⟩ := he
  have hm : x.trace = -x.trace := by
    calc
      _ = (u.val*x*(u⁻¹).val).trace := by rw [Matrix.trace_mul_comm,Units.inv_mul_cancel_left]
      _ = _ := by rw [h,neg_mul,mul_assoc,Units.mul_inv,mul_one,Matrix.trace_neg]
  change x.trace = 0
  linarith

theorem trace_blind {t e : QMat} (he : IsUnit e) (ht : t*e=e*t) :
    (tr ℚ KSFull.C).smulRight 1 ∈ blind ℚ t e := by
  intro x _ hx
  have ha : e*(t*x) = -(t*x*e) := by
    rw [← mul_assoc,← ht,mul_assoc,hx,mul_neg,mul_assoc]
  simp only [LinearMap.smulRight_apply,trace_odd_unit he hx,trace_odd_unit he ha,
    zero_smul,mul_zero,zero_mul,neg_zero,true_and]

theorem pair_data (hd : d≠0) :
    (adjoint Actual.χ Actual.skew).ρ Actual.factor = Actual.factor ∧
    (adjoint Actual.χ Actual.skew).ρ (witness hd) = -witness hd ∧
    Actual.factor * witness hd = witness hd * Actual.factor ∧
    Actual.factor * trial = trial * Actual.factor ∧
    witness hd * trial = -(trial * witness hd) := by
  let F := system hd
  let J := adjoint Actual.χ Actual.skew
  have hf (i) : J.ρ (F.E i) = F.E i := (adjoint_fixed _ _ _).mpr (compatible hd i)
  have ht : four.card = 4 := by decide +kernel
  have hx : five.card = 5 := by decide +kernel
  have ha (i) (hi : i∉four) : F.E i * Actual.factor = Actual.factor * F.E i := by
    apply (F.τ_fixed _ _).mp
    rw [Actual.factor,← steady hd four (by decide +kernel),F.word_sign,Family.label,ht,
      ite_eq_left (by decide : (4:ℕ)%2=0),ite_eq_right hi]
  have hb (i) (hi : i∈five) : F.E i * trial = trial * F.E i := by
    apply (F.τ_fixed _ _).mp
    rw [trial,← steady hd five (by decide +kernel),F.word_sign,Family.label,hx,
      ite_eq_right (by decide : (5:ℕ)%2≠0),ite_eq_right (Finset.notMem_compl.mpr hi)]
  have hc : F.E 1 * trial = -(trial * F.E 1) := by
    rw [← F.shift,trial,← steady hd five (by decide +kernel),F.word_sign,Family.label,hx,
      ite_eq_right (by decide : (5:ℕ)%2≠0),ite_eq_left (by decide +kernel),neg_mul]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [Actual.factor,table.reverse_word _ table_self,ht]
    norm_num [Family.revSign]
  · change J.ρ (F.E 6 * F.E 1) = -(F.E 6 * F.E 1)
    rw [J.reverse,hf,hf,F.anti _ _ (by decide)]
  · change Actual.factor * (F.E 6 * F.E 1) = F.E 6 * F.E 1 * Actual.factor
    rw [mul_assoc,ha 1 (by decide +kernel),← mul_assoc (F.E 6),ha 6 (by decide +kernel),mul_assoc]
  · rw [Actual.factor,← steady hd four (by decide +kernel)]
    apply F.commute_sublist
    exact fun i hi => hb _ ((by decide +kernel : four⊆five) (Finset.mem_toList.mp hi))
  · change F.E 6 * F.E 1 * trial = -(trial * (F.E 6 * F.E 1))
    rw [mul_assoc,hc,mul_neg,← mul_assoc,hb 6 (by decide +kernel),mul_assoc]

end Budget
end
end KSFinal
