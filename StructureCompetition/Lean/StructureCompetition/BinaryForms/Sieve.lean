module

public import StructureCompetition.BinaryForms.Admissible

/-! A geometric series filters the trigonometric expansion of a sum of pure powers. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {e : ℝ}

theorem sum_unity {z : ℂ} (hz : z^k=1) :
    ∑ i∈Finset.range k, z^i = if z=1 then (k:ℂ) else 0 := by
  classical
  by_cases h : z=1
  · subst z
    simp
  rw [ite_eq_right h]
  apply (mul_eq_zero.mp _).resolve_right (sub_ne_zero.mpr h)
  rw [geom_sum_mul,hz,sub_self]

theorem Admissible.root (h : Admissible d k e) (j : ℕ) :
    ((e:ℂ)/cis (mode d j*step k))^k=1 := by
  rw [div_pow,←cis_mul,mul_left_comm,turns h.grid_pos,mode_pi,←Complex.ofReal_pow,
    h.power,Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,div_self]
  exact pow_ne_zero _ (by norm_num)

theorem mode_shift (d k i j : ℕ) (e s t : ℝ) :
    e^i*cos (mode d j*(t-node k s i)) =
      (cis (mode d j*(t-s))*((e:ℂ)/cis (mode d j*step k))^i).re := by
  have he : mode d j*(t-node k s i)=mode d j*(t-s)-i*(mode d j*step k) := by
    unfold node
    ring
  rw [he,←cis_real,cis_sub,cis_mul,div_pow]
  rw [show cis (mode d j*(t-s))*((↑e:ℂ)^i / cis (mode d j*step k)^i)=
      ↑(e^i)*(cis (mode d j*(t-s))/cis (mode d j*step k)^i) by
        rw [Complex.ofReal_pow];ring,Complex.re_ofReal_mul]

theorem sieve (h : Admissible d k e) (j : ℕ) (s t : ℝ) :
    ∑ i∈Finset.range k, e^i*cos (mode d j*(t-node k s i)) =
      if cis (mode d j*step k)=(e:ℂ) then k*cos (mode d j*(t-s)) else 0 := by
  classical
  simp only [mode_shift,←Complex.re_sum,←Finset.mul_sum]
  rw [sum_unity (h.root j)]
  have eq : ((e:ℂ)=cis (mode d j*step k)) ↔ cis (mode d j*step k)=(e:ℂ) := eq_comm
  simp only [div_eq_one_iff_eq (cis_ne _),eq]
  split
  · rw [←Complex.ofReal_natCast,Complex.re_mul_ofReal,cis_real,mul_comm]
  simp

def packet (d k : ℕ) (e s : ℝ) := ∑ i∈Finset.range k, e^i • axis d (node k s i)

theorem packet_form (d k : ℕ) (e s : ℝ) : Form d (packet d k e s) :=
  natDegree_sum_le_of_forall_le _ _ (fun _ _ => (axis_form _ _).scale _)

theorem packet_trace (d k : ℕ) (e s t : ℝ) :
    traceForm d (packet d k e s) t = ∑ i∈Finset.range k, e^i*cos (t-node k s i)^d := by
  rw [packet,trace_sum]
  simp only [trace_scale,axis_value]

theorem packet_expansion (h : Admissible d k e) (s t : ℝ) :
    2^d*traceForm d (packet d k e s) t =
      k*∑ j∈modes d k e, (d.choose j:ℝ)*cos (mode d j*(t-s)) := by
  classical
  rw [packet_trace,Finset.mul_sum]
  calc
    _ = ∑ i∈Finset.range k, ∑ j∈Finset.range (d+1),
        (d.choose j:ℝ)*(e^i*cos (mode d j*(t-node k s i))) := by
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [mul_left_comm,cosine_power,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = _ := by
      rw [Finset.sum_comm,modes,Finset.sum_filter,Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [←Finset.mul_sum,sieve h]
      split <;> ring

end
end StructureCompetition.BinaryForms
