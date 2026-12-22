module

public import StructureCompetition.BinaryForms.Balance

/-! Angular stationarity and the one-line and two-line support equations. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ} {s t : ℝ}

theorem mixture_derivative (d : ℕ) (S : Finset ℝ) (a : ℝ → ℝ) (t : ℝ) :
    traceForm d (rotor d (mixture d S a)) t =
       ∑ s ∈ S, a s * (d*cos (t-s)^(d-1)*(-sin (t-s))) := by
  apply (trace_derivative (mixture_form _ _ _) t).unique
  have eq : traceForm d (mixture d S a) = fun x => ∑ s ∈ S, a s * cos (x-s)^d :=
    funext (mixture_value _ _ _)
  rw [eq]
  apply HasDerivAt.fun_sum (A := fun s x => a s * cos (x-s)^d)
  intro s _
  have h : HasDerivAt (fun x => cos (x-s)) (-sin (t-s)) t := by
    simpa using ((hasDerivAt_id' t).sub_const s).cos
  exact (h.pow d).const_mul (a s)

theorem Support.stationary (h : Support d P S w) (ha : Active d P t) :
    (∑ s ∈ S, w s * traceForm d P s * (d*cos (t-s)^(d-1)*(-sin (t-s))))=0 := by
  rw [←mixture_derivative,←h.repr]
  exact contact_stationary h.form h.unit.le ha

theorem Support.single (h : Support d P {s} w) :
    w s=1 ∧ P=traceForm d P s • axis d s := by
  have he := h.repr
  simp only [mixture,Finset.sum_singleton] at he
  have hv := congrArg (fun Q => traceForm d Q s) he
  rw [trace_scale,axis_value,sub_self,cos_zero,one_pow,mul_one] at hv
  have hw : w s=1 := mul_right_cancel₀ (h.sign s (by simp)).ne
    (by rw [one_mul]; exact hv.symm)
  rw [hw,one_mul] at he
  exact ⟨hw,he⟩

theorem Support.perpendicular (h : Support d P {s,t} w) (hn : s≠t) (hd : 0<d) :
    cos (s-t)=0 := by
  have hs : s ∈ ({s,t} : Finset ℝ) := by simp
  have ht : t ∈ ({s,t} : Finset ℝ) := by simp
  have hv := h.stationary (h.sign s hs)
  rw [Finset.sum_pair hn,sub_self,sin_zero,neg_zero,mul_zero,mul_zero,zero_add] at hv
  by_contra he
  have hc := arc_nonzero (h.location t ht) (h.location s hs) hn.symm
  exact (mul_ne_zero (mul_ne_zero (h.pos _ ht).ne' (h.sign _ ht).ne)
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ he))
      (neg_ne_zero.mpr hc))) hv

theorem cosine_rev (s t : ℝ) : cos (s-t)=cos (t-s) := by rw [←neg_sub,cos_neg]

theorem Support.pair_first (h : Support d P {s,t} w) (hn : s≠t) (hd : 0<d) : w s=1 := by
  have hv := congrArg (fun Q => traceForm d Q s) h.repr
  rw [mixture_value,Finset.sum_pair hn,sub_self,cos_zero,one_pow,mul_one,
    h.perpendicular hn hd,zero_pow hd.ne',mul_zero,add_zero] at hv
  exact mul_right_cancel₀ (h.sign s (by simp)).ne (by rw [one_mul];exact hv.symm)

theorem Support.double (h : Support d P {s,t} w) (hn : s≠t) (hd : 0<d) :
    w s=1 ∧ w t=1 ∧ cos (s-t)=0 ∧
      P=traceForm d P s • axis d s+traceForm d P t • axis d t := by
  have hw := h.pair_first hn hd
  have hh : Support d P {t,s} w := by rwa [Finset.pair_comm]
  have hv := hh.pair_first hn.symm hd
  refine ⟨hw,hv,h.perpendicular hn hd,h.repr.trans ?_⟩
  simp only [mixture,Finset.sum_pair hn,hw,hv,one_mul]

end
end StructureCompetition.BinaryForms
