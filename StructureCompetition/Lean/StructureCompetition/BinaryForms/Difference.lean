module

public import StructureCompetition.BinaryForms.Cancellation

/-! At each nonzero anchor a difference of signed contact expansions has the sign of its net coefficient. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P Q : ℝ[X]} {S T : Finset ℝ} {w v : ℝ → ℝ} {b x : ℝ}

def amplitude (d : ℕ) (P : ℝ[X]) (S : Finset ℝ) (w : ℝ → ℝ) (x : ℝ) :=
  if x∈S then w x*traceForm d P x else 0

theorem Lift.amplitude_eq (h : Lift d P b S w) (u : Finset ℝ) (hs : S⊆u) :
    P=mixture d u (amplitude d P S w) := by
  refine h.repr.trans (Finset.sum_subset_zero_on_sdiff hs ?_ ?_)
  · intro x hx
    simp [amplitude,(Finset.mem_sdiff.mp hx).2]
  intro x hx
  simp [amplitude,hx]

theorem difference_repr (h : Lift d P b S w) (k : Lift d Q b T v) :
    P-Q = mixture d ((S∪T).filter (fun x => amplitude d P S w x-amplitude d Q T v x≠0))
      (amplitude d P S w-amplitude d Q T v) := by
  let a := amplitude d P S w
  let c := amplitude d Q T v
  have he : P-Q=mixture d (S∪T) (a-c) := by
    calc
      _ = mixture d (S∪T) a-mixture d (S∪T) c :=
        congrArg₂ (·-·) (h.amplitude_eq _ Finset.subset_union_left)
          (k.amplitude_eq _ Finset.subset_union_right)
      _ = _ := by simp only [mixture,Pi.sub_apply,sub_smul,Finset.sum_sub_distrib]
  refine he.trans (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
  intro s hs ne
  have hz : a s-c s=0 := not_ne_iff.mp (fun h => ne (Finset.mem_filter.mpr ⟨hs,h⟩))
  simp only [Pi.sub_apply,hz,zero_smul]

theorem signed_margin {a y : ℝ} (ha : |a|=1) (hy : |y|≤1) (he : a-y≠0) :
    0<a*(a-y) := by
  rcases eq_or_eq_neg_of_abs_eq ha with rfl|rfl
  · rw [one_mul]
    exact lt_of_le_of_ne (sub_nonneg.mpr (abs_le.mp hy).2) he.symm
  rw [neg_one_mul,neg_pos]
  exact lt_of_le_of_ne (sub_nonpos.mpr (abs_le.mp hy).1) he

theorem Lift.margin (h : Lift d P b S w) (hq : Feasible d Q)
    (hx : x∈S) (he : traceForm d (P-Q) x≠0) :
    0<amplitude d P S w x*traceForm d (P-Q) x := by
  rw [trace_sub] at he ⊢
  rw [amplitude,ite_eq_left hx,mul_assoc]
  exact mul_pos (h.pos _ hx)
    (signed_margin (h.sign _ hx) ((trace_le _ _ _).trans hq) he)

theorem difference_sign (h : Lift d P b S w) (k : Lift d Q b T v)
    (hx : x∈S∪T) (he : traceForm d (P-Q) x≠0) :
    0<(amplitude d P S w x-amplitude d Q T v x)*traceForm d (P-Q) x := by
  have hn : traceForm d (Q-P) x≠0 := by
    rw [trace_sub] at he ⊢
    exact sub_ne_zero.mpr (sub_ne_zero.mp he).symm
  have tr : traceForm d (Q-P) x= -traceForm d (P-Q) x := by
    rw [trace_sub,trace_sub,neg_sub]
  by_cases hs : x∈S
  · have hp := h.margin k.unit.le hs he
    by_cases ht : x∈T
    · have hv := k.margin h.unit.le ht hn
      rw [tr] at hv
      linarith only [hp,hv]
    rw [show amplitude d Q T v x=0 by simp [amplitude,ht],sub_zero]
    exact hp
  have ht := (Finset.mem_union.mp hx).resolve_left hs
  have hv := k.margin h.unit.le ht hn
  rw [tr] at hv
  rw [show amplitude d P S w x=0 by simp [amplitude,hs],zero_sub]
  linarith only [hv]

theorem difference_double (h : Lift d P b S w) (k : Lift d Q b T v)
    (hx : x∈S∪T) (he : traceForm d (P-Q) x=0) :
    Vanishes (traceForm d (P-Q)) x 2 := by
  have eq := sub_eq_zero.mp ((trace_sub d P Q x).symm.trans he)
  have hp : Active d P x := by
    rcases Finset.mem_union.mp hx with hs|ht
    · exact h.sign _ hs
    rw [Active,eq]
    exact k.sign _ ht
  have hq : Active d Q x := by rw [Active,←eq];exact hp
  have hg := (trace_derivative h.form x).sub (trace_derivative k.form x)
  rw [contact_stationary h.form h.unit.le hp,contact_stationary k.form k.unit.le hq,sub_zero] at hg
  refine ⟨he,?_,trivial⟩
  rw [show traceForm d (P-Q)=traceForm d P-traceForm d Q from funext (trace_sub _ _ _),hg.deriv]

end
end StructureCompetition.BinaryForms
