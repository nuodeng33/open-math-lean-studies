module

public import StructureCompetition.BinaryForms.Labels

/-! The radial, pure-power and equally spaced representatives have their stated labels. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {s : ℝ} {z : Bool}

theorem radial_rep (n : ℕ) : Represents (2*n) (radial n) 0 true := by
  have he : contacts (2*n) (radial n)=period := by
    ext t
    simp [contacts,Active,radial_trace]
  have hi : period.Infinite := Set.Ioc_infinite (by linarith [pi_pos])
  refine ⟨label_eq.mpr ⟨by rw [he,hi.ncard],⟨fun _ => rfl,fun _ =>
    ⟨even_two_mul n,fun x y => by rw [radial_trace,radial_trace,one_mul];exact zero_le_one⟩⟩⟩,
    1,0,1,one_ne_zero,abs_one,fun t => ?_⟩
  simp [reference,radial_trace]

theorem axis_rep (hd : 0<d) (hs : s∈period) (he : Even d ↔ z=true) :
    Represents d (axis d s) 1 z := by
  have hh : Support d (axis d s) {s} (fun _ => 1) := by simpa using axis_support d hs abs_one
  refine ⟨label_eq.mpr ⟨by rw [hh.single_all hd,Set.ncard_singleton],?_⟩,
    1,-s,1,one_ne_zero,abs_one,fun t => ?_⟩
  · exact ⟨fun h => he.mp h.1,fun h => ⟨he.mpr h,fun x y => by
      rw [axis_value,axis_value]
      exact mul_nonneg ((he.mpr h).pow_nonneg _) ((he.mpr h).pow_nonneg _)⟩⟩
  simp [reference,axis_value,sub_eq_add_neg]

theorem regular_translation (d k : ℕ) (e s t : ℝ) :
    traceForm d (regular d k e s) t=traceForm d (regular d k e 0) (t-s) := by
  rw [regular,regular,trace_scale,trace_scale,packet_trace,packet_trace]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [show t-node k s i=t-s-node k 0 i by unfold node;ring]

theorem regular_positive (h : Admissible d k 1) (s x : ℝ) : 0≤traceForm d (regular d k 1 s) x := by
  have he : Even d := h.2.elim (fun hh => hh.2.1) (fun hh => by norm_num at hh)
  rw [regular,trace_scale,packet_trace]
  exact mul_nonneg (inv_pos.mpr (mul_pos (Nat.cast_pos.mpr h.grid_pos) h.value_pos)).le
    (Finset.sum_nonneg (fun i _ => by rw [one_pow,one_mul];exact he.pow_nonneg _))

theorem regular_changes (h : Admissible d k (-1)) (s : ℝ) :
    ¬SingleSign (traceForm d (regular d k (-1) s)) := by
  intro he
  have hv := he (node k s 0) (node k s 1)
  rw [regular_node h,regular_node h,pow_zero,pow_one,one_mul] at hv
  norm_num at hv

theorem regular_rep (h : Admissible d k (orientation z)) (s : ℝ) :
    Represents d (regular d k (orientation z) s) k z := by
  refine ⟨label_eq.mpr ⟨regular_contact_count h s,?_⟩,1,-s,1,one_ne_zero,abs_one,fun t => ?_⟩
  · cases z with
    | false =>
      exact ⟨fun hi => (regular_changes (show Admissible d k (-1) from h) s hi.2).elim,
        fun hi => (Bool.false_ne_true hi).elim⟩
    | true =>
      have hg : Admissible d k 1 := h
      have he : Even d := hg.2.elim (fun hh => hh.2.1) (fun hh => by norm_num at hh)
      exact ⟨fun _ => rfl,fun _ => ⟨he,fun x y => mul_nonneg (regular_positive hg s x)
        (regular_positive hg s y)⟩⟩
  have hk := h.1
  rw [reference,ite_eq_right (by omega : k≠0),ite_eq_right (by omega : k≠1),
    ite_eq_right (by omega : k≠2),one_mul,one_mul,←sub_eq_add_neg,regular_translation]

end
end StructureCompetition.BinaryForms
