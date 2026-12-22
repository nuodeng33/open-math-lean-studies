module

public import StructureCompetition.BinaryForms.SmallArc

/-! A full critical arc joins opposite unit values, has length at least π/d and contains a large derivative. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {x y t : ℝ}

structure FullArc (d : ℕ) (P : ℝ[X]) (x y : ℝ) : Prop where
  form : Form d P
  feasible : Feasible d P
  left : Active d P x
  right : Active d P y
  lt : x<y
  regular : ∀ t∈Ioo x y, traceForm d (rotor d P) t≠0

theorem FullArc.values (h : FullArc d P x y) :
    |traceForm d P y-traceForm d P x|=2 ∧
      |arcsin (traceForm d P y)-arcsin (traceForm d P x)|=π := by
  have ht := opposite_at_gap h.form h.left h.right h.lt h.regular
  rcases h.left.sign with hl|hl <;> rcases h.right.sign with hr|hr <;>
    rw [hl,hr] at ht ⊢ <;> norm_num [arcsin_one,arcsin_neg_one] at *
  · rw [show -(π/2)-π/2= -π by ring,abs_neg,abs_of_pos pi_pos]

theorem FullArc.inactive (h : FullArc d P x y) (ht : t∈Ioo x y) :
    |traceForm d P t|<1 :=
  lt_of_le_of_ne ((trace_le _ _ _).trans h.feasible)
    (fun ha => h.regular _ ht (contact_stationary h.form h.feasible ha))

theorem FullArc.sample (h : FullArc d P x y) :
    ∃ t∈Ioo x y, |traceForm d (rotor d P) t| * (y-x)=2 := by
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope _ _ h.lt (trace_continuous _ _).continuousOn
    (fun z _ => trace_derivative h.form z)
  exact ⟨t,ht,by rw [he,abs_div,h.values.1,abs_of_pos (sub_pos.mpr h.lt),
    div_mul_cancel₀ _ (sub_pos.mpr h.lt).ne']⟩

theorem FullArc.length (h : FullArc d P x y) (hd : 0<d) : step d≤y-x := by
  let f (t) := arcsin (traceForm d P t)
  let g (t) := traceForm d (rotor d P) t/Real.sqrt (1-traceForm d P t^2)
  have hg (t) (ht : t∈Ioo x y) : HasDerivAt f (g t) t := by
    obtain ⟨hl,hu⟩ := abs_lt.mp (h.inactive ht)
    have hh := (hasDerivAt_arcsin hl.ne' hu.ne).comp t (trace_derivative h.form t)
    rw [one_div,←div_eq_inv_mul] at hh
    exact hh
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f g h.lt
    (continuous_arcsin.comp (trace_continuous _ _)).continuousOn hg
  have hp : 0<1-traceForm d P t^2 := sub_pos.mpr (by
    rw [←sq_abs]
    exact pow_lt_one₀ (abs_nonneg _) (h.inactive ht) (by decide))
  have hb : |g t|≤d := by
    apply abs_le_of_sq_le_sq _ (Nat.cast_nonneg _)
    unfold g
    rw [div_pow,Real.sq_sqrt hp.le,div_le_iff₀ hp]
    have hi := bernstein hd h.form h.feasible t
    rw [div_pow,←le_sub_iff_add_le',div_le_iff₀ (by positivity)] at hi
    linarith only [hi]
  rw [he,abs_div,abs_of_pos (sub_pos.mpr h.lt),div_le_iff₀ (sub_pos.mpr h.lt)] at hb
  unfold f at hb
  rw [h.values.2] at hb
  exact (div_le_iff₀ (by positivity : 0<(d:ℝ))).mpr (hb.trans_eq (mul_comm _ _))

end
end StructureCompetition.BinaryForms
