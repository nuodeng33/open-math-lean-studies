module

public import StructureCompetition.IsolatedGaps.BasisField

/-! A drop from thirty-two to twenty-four saves the eighth coefficient of the twelve. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

abbrev D₀ := pivots .six

lemma mem_first_rows {i : ℕ} : i ∈ D₀ ↔ i=32 ∨ i=20 ∨ i=12 ∨ i=8 ∨ i=4 ∨ i=2 ∨ i=1 ∨ i=0 := by
  simp only [D₀,pivots,rows,baseRows,Finset.mem_insert,Finset.mem_singleton]
  rfl

variable {V : Reg} {e : ℕ → ℝ[X]} {s : Finset ℝ} {p q : ℝ[X]}

lemma low_in_six (he : GateRows V D₀ e) (hp : p ∈ V) (hz : p.coeff 32 = 0) :
    p.natDegree ≤ 20 := by
  by_cases hn : p = 0
  · simp [hn]
  have h := mem_first_rows.mp (he.shape _ hp hn)
  have hne : p.natDegree ≠ 32 := by
    intro h'
    apply leadingCoeff_ne_zero.mpr hn
    rwa [← coeff_natDegree,h']
  omega

lemma row28 (he : GateRows V D₀ e) (hp : GateInput V p) (hq : GateInput V q)
    (hd : p.natDegree = 20) (hf : q.natDegree = 12)
    (hz : (rowRemainder D₀ e (p*q)).natDegree = 24) :
    (p*q).coeff 28 = (e 32).coeff 28 := by
  let u := rowProjection D₀ e (p*q)
  have h₃₂ : 32 ∈ D₀ := by decide
  have hu (i : ℕ) (hi : 24 < i) : (p*q).coeff i = u.coeff i := by
    have hh := coeff_eq_zero_of_natDegree_lt (hz.trans_lt hi)
    rw [rowRemainder,coeff_sub] at hh
    exact sub_eq_zero.mp hh
  have ht : (p*q).coeff 32 = 1 := by
    have hh := hp.monic.natDegree_mul hq.monic
    rw [hd,hf] at hh
    change (p*q).natDegree = 32 at hh
    exact hh ▸ (hp.monic.mul hq.monic).coeff_natDegree
  have hj : (u-e 32).coeff 32 = 0 := by
    rw [coeff_sub,← hu 32 (by decide),ht,he.top h₃₂,sub_self]
  have hh := low_in_six he (V.sub_mem (he.proj_mem _) (he.stored _ h₃₂)) hj
  have hv := coeff_eq_zero_of_natDegree_lt (hh.trans_lt (by decide : 20 < 28))
  rw [coeff_sub] at hv
  exact (hu _ (by decide)).trans (sub_eq_zero.mp hv)

lemma known_partial (he : GateRows V D₀ e) (hr : Recorded s D₀ e) (hq : GateInput V q)
    (hf : q.natDegree = 12) (hk : ∀ i ∈ (lowInputs D₀ 12).erase 8, q.coeff i ∈ scalars s) :
    Known s (q-C (q.coeff 8)*e 8) := by
  have h₈ : 8 ∈ D₀ := by decide
  apply hr.recover he (V.sub_mem hq.mem (mul_C_mem _ (he.stored _ h₈)))
  intro i hi
  rw [coeff_sub,coeff_C_mul,he.diagonal _ h₈ _ hi]
  by_cases hh : 8 = i
  · subst i
    simp
  rw [ite_eq_right hh,mul_zero,sub_zero]
  rcases Nat.eq_zero_or_pos i with rfl|hp
  · rw [hq.vanishes]
    exact (scalars s).zero_mem
  rcases lt_trichotomy i 12 with h|h|h
  · exact hk _ (Finset.mem_erase.mpr ⟨Ne.symm hh,Finset.mem_filter.mpr ⟨hi,hp,h⟩⟩)
  · rw [h,← hf,hq.monic.coeff_natDegree]
    exact (scalars s).one_mem
  rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt h)]
  exact (scalars s).zero_mem

theorem saved_eighth (he : GateRows V D₀ e) (hr : Recorded s D₀ e)
    (hp : GateInput V p) (hq : GateInput V q)
    (hd : p.natDegree = 20) (hf : q.natDegree = 12)
    (hz : (rowRemainder D₀ e (p*q)).natDegree = 24)
    (hk : Known s p) (ha : Known s (q-C (q.coeff 8)*e 8)) : Known s q := by
  have h₈ : 8 ∈ D₀ := by decide
  have ht : (p*e 8).coeff 28 = 1 := by
    rw [show 28=20+8 by decide,coeff_mul_add_eq_of_natDegree_le hd.le (he.bound _ h₈),
      he.top h₈,mul_one,← hd,hp.monic.coeff_natDegree]
  have hb := (hk.mul ha) 28
  rw [mul_sub,mul_left_comm p (C (q.coeff 8)),coeff_sub,coeff_C_mul,ht,mul_one,
    row28 he hp hq hd hf hz] at hb
  have he' := (scalars s).sub_mem (hr 32 (by decide) 28) hb
  rw [sub_sub_cancel] at he'
  simpa only [sub_add_cancel] using ha.add ((hr _ h₈).scale he')

end

end StructureCompetition.IsolatedGaps
