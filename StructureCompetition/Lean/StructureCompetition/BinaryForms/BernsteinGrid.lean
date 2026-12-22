module

public import StructureCompetition.BinaryForms.BernsteinPhase

/-! A complete grid of strict opposite inequalities in the half-turn ending at the comparison point. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {a b s t u : ℝ}

theorem node_gap (hd : 0<d) {g : ℝ × ℝ} (h : Gap (sites d s) g) :
    g.2=g.1+step d := by
  obtain ⟨i,hi,he⟩ := Finset.mem_image.mp h.left
  obtain ⟨j,hj,hv⟩ := Finset.mem_image.mp h.right
  have hm := node_strict hd s
  have ht : i<j := hm.lt_iff_lt.mp (he.trans_lt (h.lt.trans_eq hv.symm))
  have hn : i+1<d := lt_of_le_of_lt ht (Finset.mem_range.mp hj)
  have hg := h.next _ (node_mem hn s)
    (he.symm.trans_lt (hm (Nat.lt_succ_self i)))
  have hh := le_antisymm hg ((hm.monotone ht).trans_eq hv)
  rw [hh,node_succ,he]

theorem wave_changes (hd : 0<d) (x a b : ℝ) :
    traceForm d (a • wave d b) (x+step d)= -traceForm d (a • wave d b) x := by
  rw [trace_scale,trace_scale,wave_trace,wave_trace,mul_add,turns hd,
    ←add_assoc,cos_add_pi,mul_neg]

theorem large_grid (hd : 0<d) (hu : u∈Ioo 0 π) (ha : 1 < |a|) (t : ℝ) :
    ∃ s, (∀ x∈sites d s, x∈Ioo (t-π) t) ∧
      ∀ x∈sites d s, 1 < |traceForm d (a • wave d (u-d*t)) x| := by
  let s := t-π+(π-u)/d
  have hp : 0<(d:ℝ) := by positivity
  have h₀ : 0<(π-u)/d := div_pos (sub_pos.mpr hu.2) hp
  have h₁ : (π-u)/d<step d := div_lt_div_of_pos_right (sub_lt_self _ hu.1) hp
  refine ⟨s,?_,?_⟩
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
    have hl := (node_strict hd s).monotone (Nat.zero_le j)
    have hr := (node_location (Finset.mem_range.mp hj) s).2
    rw [node_zero] at hl
    unfold s at hl hr
    exact ⟨by linarith only [hl,h₀],by linarith only [hr,h₁]⟩
  intro x hx
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hx
  have hv : u-d*t+d*node d s j= -((d:ℝ)*π)+π+j*π := by
    unfold node s
    linarith only [mul_div_cancel₀ (π-u) hp.ne',
      congrArg (fun z : ℝ => j*z) (turns hd)]
  rw [trace_scale,wave_trace,hv,cos_add_nat_mul_pi,cos_add_pi,cos_neg,cos_nat_mul_pi,
    abs_mul,abs_mul,abs_pow,abs_neg,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_pow,
    one_mul,mul_one]
  exact ha

end
end StructureCompetition.BinaryForms
