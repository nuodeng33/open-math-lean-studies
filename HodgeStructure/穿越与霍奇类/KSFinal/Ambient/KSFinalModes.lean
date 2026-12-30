import KSFinalWeighted

namespace KSFinal
noncomputable section

open Polynomial
namespace Forms

variable {K I N : Type*} [Field K] [DecidableEq I] [Fintype I] [Fintype N] [DecidableEq N]
    [Invertible (2:K)] [CharZero K] (F : Family K I (Square K N))
    (C : (Square K N)ˣ) (hc : C.val.transpose = -C.val)

variable (hf : ∀ i, (F.E i).transpose * C.val = C.val * F.E i)
    (hn : Fintype.card N = 32) (hd : Fintype.card I = 9)
include hf hn hd

theorem line_value (j : I) (s : Finset I) (x : Square K N)
    (hx : F.signs s x) (he : (adjoint C hc).ρ x = x) :
    axisLine F j x = if s.card = 8 ∧ j ∉ s then x else 0 := by
  have h1 : tr K N 1 = (32:ℕ) := by rw [← hn];exact Matrix.trace_one
  have hv : tr K N 1 ≠ 0 := by rw [h1];norm_num
  have hf' := fun i => (adjoint_fixed C hc _).mpr (hf i)
  by_cases hs : s.card = 8 ∧ j ∉ s
  · rw [ite_eq_left hs]
    have hs' : s = Finset.univ.erase j := by
      apply Finset.eq_of_subset_of_card_le
      · exact fun i hi => Finset.mem_erase.mpr
          ⟨fun h => hs.2 (h ▸ hi),Finset.mem_univ _⟩
      · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,hd,hs.1]
    rw [hs'] at hx
    obtain ⟨c,rfl⟩ := F.axis_scalar (adjoint C hc) hf'
      (F.common_scalar C hc hf' (Or.inr hd) hn) j x he hx
    rw [map_smul,axisLine_apply,F.sq,map_smul,smul_eq_mul,
      inv_mul_cancel₀ (mul_ne_zero (F.nz j) hv),one_smul]
  · rw [ite_eq_right hs]
    have hdiff : ¬∀ i, i ∈ Finset.univ.erase j ↔ i ∈ s := by
      intro h
      have h' := Finset.ext h
      apply hs
      rw [←h',Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,hd]
      simp
    obtain ⟨i,hi⟩ := not_forall.mp hdiff
    have hz : tr K N (F.E j * x) = 0 := by
      apply F.trace_odd (tr K N) Matrix.trace_mul_comm i
      rw [F.τ_mul,F.axis_sign j i,hx i]
      by_cases hh : i ∈ Finset.univ.erase j
      · have ht : i ∉ s := fun h => hi ⟨fun _ => h,fun _ => hh⟩
        rw [ite_eq_left hh,ite_eq_right ht,neg_mul]
      · have ht : i ∈ s := Classical.byContradiction fun h =>
          hi ⟨fun e => (hh e).elim,fun e => (h e).elim⟩
        rw [ite_eq_right hh,ite_eq_left ht,mul_neg]
    rw [axisLine_apply,hz,mul_zero,zero_smul]

theorem full_value (s : Finset I) (x : Square K N)
    (hx : F.signs s x) (he : (adjoint C hc).ρ x = x) :
    F.proj (tr K N) x = if s.card = 8 then x else 0 := by
  have h1 : tr K N 1 = (32:ℕ) := by rw [← hn];exact Matrix.trace_one
  have hv : tr K N 1 ≠ 0 := by rw [h1];norm_num
  have hf' := fun i => (adjoint_fixed C hc _).mpr (hf i)
  split
  · exact F.missing_one (adjoint C hc) hf'
      (F.common_scalar C hc hf' (Or.inr hd) hn)
      (tr K N) Matrix.trace_mul_comm hv s x he hx (by omega)
  · exact F.proj_residual (tr K N) Matrix.trace_mul_comm s x hx (by omega)

theorem target_value (j : I) (s : Finset I) (x : Square K N)
    (hx : F.signs s x) (he : (adjoint C hc).ρ x = x) :
    (eraseAxis F j).proj (tr K N) x = if s.card = 8 ∧ j ∈ s then x else 0 := by
  have h := DFunLike.congr_fun (line_restore F j) x
  rw [LinearMap.add_apply,line_value F C hc hf hn hd j s x hx he,
      full_value F C hc hf hn hd s x hx he] at h
  rw [eq_sub_of_add_eq h]
  by_cases hs : s.card=8 <;> by_cases hj : j ∈ s <;> simp [hs,hj]

theorem full_signal (s : Finset I) (x : Square K N)
    (hx : F.signs s x) (he : (adjoint C hc).ρ x = x) :
    F.response (tr K N) x =
      (if s.card = 8 then (46:K) else (4*(s.card:K) - 18)) • x := by
  have h1 : tr K N 1 = (32:ℕ) := by rw [← hn];exact Matrix.trace_one
  rw [Family.response_val,h1,full_value F C hc hf hn hd s x hx he,
    sum_signs s _ x hx,hd,smul_smul]
  by_cases hs : s.card=8
  · rw [ite_eq_left hs,ite_eq_left hs,hs,← sub_smul]
    norm_num
  · rw [ite_eq_right hs,ite_eq_right hs,smul_zero,zero_sub,← neg_smul]
    congr 1
    push_cast
    ring

end Forms
end
end KSFinal
