import KSFinalDefect

namespace KSFinal
noncomputable section
namespace Quartic


open KSFull KSFinal.Actual KSFinal.Forms KSClifford
variable {d : ℚ} {x y : Fin 8 → ℝ}

local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)


theorem observed_signals :
    read observedQ trial = (-2:ℚ) • trial ∧
      read observedQ (Actual.factor*trial) = (46:ℚ) • (Actual.factor*trial) := by
  let J := adjoint Actual.χ Actual.skew
  let u := (table.word four).val
  let z := (table.word five).val
  have hr : five.card=5 := by decide +kernel
  have ht : four.card=4 := by decide +kernel
  have hs : (fiveᶜ : Finset Axis).card=4 := by decide +kernel
  have hdis : Disjoint fiveᶜ four := by decide +kernel
  have hu : table.signs four u := by
    intro i
    simpa only [Family.label,ht,show 4%2=0 by decide,ite_true] using table.word_sign i four
  have hz : table.signs fiveᶜ z := by
    intro i
    simpa only [Family.label,hr,show 5%2≠0 by decide,ite_false] using table.word_sign i five
  have hu' : J.ρ u = u := by
    change J.ρ (table.word four).val = (table.word four).val
    rw [table.reverse_word J table_self,ht]
    norm_num [Family.revSign]
  have hz' : J.ρ z = z := by
    change J.ρ (table.word five).val = (table.word five).val
    rw [table.reverse_word J table_self,hr]
    norm_num [Family.revSign]
  have hc : u*z=z*u := by
    apply table.commute_sublist
    intro i hi
    have hn : i ∉ fiveᶜ := fun e => (Finset.disjoint_left.mp hdis e) (Finset.mem_toList.mp hi)
    exact (table.τ_fixed _ _).mp ((hz i).trans (ite_eq_right hn))
  have hm : J.ρ (u*z) = u*z := by rw [J.reverse,hz',hu',hc]
  have hh := table_signal _ _ (table.signs_union _ _ hdis z u hz hu) hm
  rw [Finset.card_union_of_disjoint hdis,hs,ht,ite_eq_left (by decide)] at hh
  have hx := table_signal _ _ hz hz'
  rw [hs,ite_eq_right (by decide : (4:ℕ) ≠ 8),show 4*((4:ℕ):ℚ)-18 = -2 by norm_num] at hx
  exact ⟨hx,hh⟩

theorem defect_observed : defect observedQ = (48:ℚ) • testUnit.val := by
  rw [defect_val,observed_signals.1,observed_signals.2,mul_smul_comm,
    ← sub_smul,testUnit_val]
  norm_num

theorem certificate_observed : certificate observedQ = 1 := by
  rw [certificate_val,defect_observed,mul_smul_comm,Units.inv_mul,Matrix.trace_smul,
      Matrix.trace_one,smul_eq_mul]
  norm_num [KSFull.C]

theorem not_products (hd : d ≠ 0) (he : vDot ℝ d x y=0) (hc : complete d x y) :
    observedQ ∉ generatedByTwo d x y := by
  intro h
  exact one_ne_zero (certificate_observed.symm.trans (certificate_zero hd he hc h))

end Quartic
end
end KSFinal
