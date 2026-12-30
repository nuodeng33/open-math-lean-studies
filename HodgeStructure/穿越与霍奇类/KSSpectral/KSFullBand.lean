import KSFullSystems
namespace KSClifford.System
open Finset KSSpectrum
variable {K I N : Type*} [Field K] [Fintype N] [DecidableEq N]
variable (F : System K I N)

theorem trace_axes [DecidableEq I] [CharZero K] (i j : I) :
    (F.E i * F.E j).trace = if i = j then F.ν i * Fintype.card N else 0 := by
  by_cases h : i = j
  · subst j
    rw [F.sq, Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,ite_eq_left rfl]
  · rw [ite_eq_right h]
    have h' := congrArg Matrix.trace (F.anti i j h)
    rw [Matrix.trace_neg,Matrix.trace_mul_comm (F.E j)] at h'
    have : 2 * (F.E i * F.E j).trace = 0 := by linear_combination h'
    exact (mul_eq_zero.mp this).resolve_left (by norm_num)

theorem reflect_axis [DecidableEq I] (i j : I) :
    F.reflect i (F.E j) = (if i = j then (2:K) • F.E j else 0) - F.E j := by
  by_cases h : i = j
  · subst j
    rw [F.reflectApply,F.sq,smul_mul_assoc,one_mul,inv_smul_smul₀ (F.nz _),
        ite_eq_left rfl,two_smul,add_sub_cancel_right]
  · rw [F.reflectApply,F.anti _ _ h,neg_mul,Matrix.mul_assoc,F.sq,mul_smul_comm,mul_one,
     smul_neg,inv_smul_smul₀ (F.nz _),ite_eq_right h,zero_sub]

variable [Fintype I]

theorem band_axis [DecidableEq I] (j : I) :
    band F.reflect (F.E j) = (2 * (Fintype.card I:K) - 4) • F.E j := by
  rw [band_apply]
  simp only [reflect_axis,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true,sum_const,card_univ]
  rw [←Nat.cast_smul_eq_nsmul K,←sub_smul,smul_smul]
  congr 1
  ring

theorem band_trace (A B : Mat K N) :
    (A * band F.reflect B).trace = (band F.reflect A * B).trace := by
  simp only [band_apply,mul_smul_comm,smul_mul_assoc,Matrix.trace_smul,
     sum_mul,mul_sum,Matrix.trace_sum,reflectTrace]

def signal : Module.End K (Mat K N) where
  toFun A := ∑ i, ((F.ν i)⁻¹ * (F.E i * A).trace) • F.E i
  map_add' := by
    intro A B
    simp only [mul_add,Matrix.trace_add,add_smul,sum_add_distrib]
  map_smul' := by
    intro s A
    simp only [mul_smul_comm,Matrix.trace_smul,smul_eq_mul,
      RingHom.id_apply,smul_sum,smul_smul]
    refine sum_congr rfl fun i _ => ?_
    rw [←mul_assoc,mul_comm _ s,mul_assoc]

theorem signal_apply (A : Mat K N) :
    F.signal A = ∑ i, ((F.ν i)⁻¹ * (F.E i * A).trace) • F.E i := rfl

theorem signal_axis [DecidableEq I] [CharZero K] (i : I) :
    F.signal (F.E i) = (Fintype.card N:K) • F.E i := by
  simp only [signal_apply,trace_axes,mul_ite,mul_zero,ite_smul,zero_smul,
      sum_ite_eq',mem_univ,ite_true,inv_mul_cancel_left₀ (F.nz _)]

theorem signal_sq [DecidableEq I] [CharZero K] (A : Mat K N) :
    F.signal (F.signal A) = (Fintype.card N:K) • F.signal A := by
  rw [F.signal_apply A,map_sum,smul_sum]
  simp only [map_smul,signal_axis,smul_comm _ (Fintype.card N:K)]

theorem post [DecidableEq I] (A : Mat K N) :
    band F.reflect (F.signal A) = (2*(Fintype.card I:K)-4) • F.signal A := by
  rw [F.signal_apply A,map_sum,smul_sum]
  simp only [map_smul,band_axis,smul_comm _ (2*(Fintype.card I:K)-4)]

theorem pre [DecidableEq I] (A : Mat K N) :
    F.signal (band F.reflect A) = (2*(Fintype.card I:K)-4) • F.signal A := by
  simp only [signal_apply,band_trace,band_axis,smul_mul_assoc,Matrix.trace_smul,
      smul_eq_mul,smul_sum,smul_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_assoc,mul_comm (F.ν i)⁻¹,mul_assoc]

theorem signalSymm (A : Mat K N) : F.signal (F.symmPart A) = (2:K) • F.signal A := by
  simp only [signal_apply,traceSymm,smul_sum,smul_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [←mul_assoc,mul_comm (F.ν i)⁻¹,mul_assoc]

theorem preserved (A : Mat K N) (ha : F.good A) :
    F.good ((F.signal + band F.reflect) A) := by
  rw [LinearMap.add_apply,signal_apply,band_apply]
  exact F.goodAdd (F.goodSum _ _ (fun i => F.goodSmul _ (F.goodE i)))
    (F.goodSmul _ (F.goodSum _ _ (fun i => F.reflectGood i ha)))

end KSClifford.System
