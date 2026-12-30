import KSFinalFlatten

namespace KSFinal
noncomputable section
open Forms
namespace Triple
variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]


open Polynomial

variable [Invertible (2:K)] [CharZero K] [Fintype I] [DecidableEq I]
    (F : Family K I (Square K N)) (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)
    (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
omit [CharZero K] [DecidableEq I] in
theorem response_flatten (x : Block (Square K N)) :
    ((enlarged F).response (tr K (Fin 3 × N)) * (adjoint (form C) (form_skew C hc)).mask)
      (flatten x) = flatten (read F (adjoint C hc) (tr K N) x) := by
  rw [mul_apply_eq_comp,mask_flatten C hc]
  exact (amplify F).transport_response flatten (trace (tr K N)) (tr K (Fin 3 × N))
    trace_flatten _

include hf

theorem measured_levels (hn : 4 < Fintype.card (Fin 3 × N)) (j : Fin (Fintype.card I+1)) :
    let R := measure (form C) (form_skew C hc) (packet (enlarged F) (form C))
    let H := (adjoint (form C) (form_skew C hc)).mask
    let P := (enlarged F).proj (tr K (Fin 3 × N))
    ∃ y : Square K (Fin 3 × N), y ≠ 0 ∧ H y = y ∧
      R y = signLevel K (Fintype.card I) j.val • y ∧ P y = 0 := by
  have : Nonempty N := by
    rw [Fintype.card_prod,Fintype.card_fin] at hn
    exact Fintype.card_pos_iff.mp (by omega)
  have h1 : tr K (Fin 3 × N) 1 ≠ 0 := by
    change Matrix.trace (1 : Square K (Fin 3 × N)) ≠ 0
    rw [Matrix.trace_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨x,hx,hh,hr,hp⟩ := all_levels F (adjoint C hc)
    (fun i => (adjoint_fixed C hc _).mpr (hf i)) (tr K N)
    Matrix.trace_mul_comm (adjoint_trace C hc) j
  refine ⟨flatten x, fun h => hx (flatten.injective (h.trans (map_zero flatten).symm)),?_,?_,?_⟩
  · rw [mask_flatten C hc,hh]
  · rw [observe_packet (enlarged F) (form C) (form_skew C hc) (enlarged_axes C hc F hf) h1,
       response_flatten F C hc, hr, map_smul]
  · rw [enlarged,(amplify F).transport_projection flatten (trace (tr K N)) (tr K (Fin 3 × N)) trace_flatten,hp,map_zero]

/-- For the *actual* enlarged packet, the minimum degree of a one-variable
    polynomial recovery, with input self-adjointization for free, is exactly d+1. -/
theorem sharp_packet [Nonempty I] (hn : 4 < Fintype.card (Fin 3 × N)) :
    let R := measure (form C) (form_skew C hc) (packet (enlarged F) (form C))
    let H := (adjoint (form C) (form_skew C hc)).mask
    let P := (enlarged F).proj (tr K (Fin 3 × N))
    (∃ p : Polynomial K, aeval R p * H = P ∧ p.natDegree = Fintype.card I+1) ∧
    (∀ p : Polynomial K, aeval R p * H = P → Fintype.card I+1 ≤ p.natDegree) := by
  have : Nonempty (Fin 3 × N) := Fintype.card_pos_iff.mp (by omega)
  have h1 : tr K (Fin 3 × N) 1 ≠ 0 := by
    change Matrix.trace (1 : Square K (Fin 3 × N)) ≠ 0
    rw [Matrix.trace_one]
    exact Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨p,h,hp,_⟩ := measured_degree (enlarged F) (form C) (form_skew C hc)
    (enlarged_axes C hc F hf) hn
  refine ⟨⟨p,h,hp⟩,?_⟩
  intro q hq
  have hp0 : (enlarged F).proj (tr K (Fin 3 × N)) ≠ 0 := by
    intro he
    obtain ⟨i⟩ := ‹Nonempty I›
    have hh := (enlarged F).proj_letter _ Matrix.trace_mul_comm h1 i
    rw [he,LinearMap.zero_apply] at hh
    exact ((enlarged F).isUnit i).ne_zero hh.symm
  have hr := degree_lower _ _ _ hp0 _ (signLevel_injective (K := K) (Fintype.card I))
    (measured_levels F C hc hf hn) q hq
  rw [Fintype.card_fin] at hr
  exact hr

end Triple
end
end KSFinal
