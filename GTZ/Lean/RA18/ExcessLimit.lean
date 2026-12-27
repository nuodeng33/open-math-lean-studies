module

public import RA18.ExcessMotion
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp

/-! A weighted trace inequality for every small perturbation. Prices are solved by a fixed linear map. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Excess
open Matrix Finset Filter Topology Universal
open scoped Classical
variable {ι : Type} [Fintype ι] {r : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ}


variable {T : Finset (Finset ι)}

namespace Chart
variable (P : Chart T A w)

variable {u d : ℝ → ι → ℝ}

theorem charge_limit (a : ι → ℝ)
    (hu : Tendsto u (𝓝 0) (𝓝 0)) (hd : Tendsto d (𝓝 0) (𝓝 1)) :
    Tendsto (fun s => P.charge a (u s) (d s)) (𝓝 0) (𝓝 (P.M *ᵥ w)) := by
  refine tendsto_pi_nhds.mpr fun S => ?_
  have he : (P.M *ᵥ w) S = ∑ i, P.C S i ^ 2 := by
    rw [show (∑ i, P.C S i ^ 2) = _ from P.energy S]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [he]
  refine tendsto_finsetSum _ fun i _ => ?_
  have ht := ((tendsto_const_nhds (x := P.C S i) |>.sub
    ((tendsto_pi_nhds.mp hu i).const_mul ((P.B *ᵥ a) S))).pow 2).div
      (tendsto_pi_nhds.mp hd i) (by simp)
  simpa only [Pi.zero_apply,Pi.one_apply,mul_zero,sub_zero,div_one] using! ht

omit [Fintype ι] in
theorem scaled_limit {V : ℝ → Matrix ι (Fin r) ℝ}
    (hu : Tendsto V (𝓝 0) (𝓝 A)) (hd : Tendsto d (𝓝 0) (𝓝 1)) :
    Tendsto (fun s => scaled (V s) (d s)) (𝓝 0) (𝓝 A) := by
  refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun k => ?_
  simpa only [Pi.one_apply,Real.sqrt_one,one_mul] using!
    ((tendsto_pi_nhds.mp hd i).sqrt.mul (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu i) k))

theorem bend_limit (V : Matrix ι (Fin r) ℝ) (a : ι → ℝ)
    (hu : Tendsto u (𝓝 0) (𝓝 0)) (hd : Tendsto d (𝓝 0) (𝓝 1)) :
    Tendsto (fun s => scaled (bend V a (u s)) (d s)) (𝓝 0) (𝓝 V) := by
  apply scaled_limit _ hd
  have hc : Continuous (bend V a) := by
    unfold bend vecMulVec
    simp only [dotProduct]
    fun_prop
  simpa only [Function.comp_def,bend_zero] using! (hc.tendsto 0).comp hu

theorem variation (hm : Few T A w) (hc : T.card ≤ Fintype.card ι) (a : ι → ℝ)
    (hu : Tendsto u (𝓝 0) (𝓝 0)) (hd : Tendsto d (𝓝 0) (𝓝 1))
    {l : ℝ → ↥T → ℝ} (hl : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), d s = P.Mᵀ *ᵥ l s) :
    ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), (∑ i, w i) ≤ ∑ S, l s S * P.charge a (u s) (d s) S := by
  let e := (LinearEquiv.ofBijective P.M.mulVecLin
    ⟨P.injective hm,P.onto hm hc⟩).toContinuousLinearEquiv
  let v := fun s => e.symm (P.charge a (u s) (d s))
  have hv : Tendsto v (𝓝 0) (𝓝 w) := by
    have hq : Tendsto (fun s => P.charge a (u s) (d s)) (𝓝 0) (𝓝 (e w)) :=
      P.charge_limit a hu hd
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using! (e.symm.continuous.tendsto _).comp hq
  have he (s) : P.M *ᵥ v s = P.charge a (u s) (d s) := e.apply_symm_apply _
  have hb : Tendsto (fun s => reprice (d s) (v s)) (𝓝 0) (𝓝 w) := by
    simpa only [one_mul] using! hd.mul hv
  have hh : ∀ᶠ s : ℝ in 𝓝[>] (0:ℝ), ∀ i, 0 < d s i := by
    rw [Filter.eventually_all]
    intro i
    exact ((tendsto_pi_nhds.mp hd i).mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by simp))
  have hf := hm.toLocal.limit (bend_limit (scaled A w) a hu hd) hb
    (hh.mono (fun s hs hp S => P.bent_test a _ _ _ (he s) hs hp S))
  filter_upwards [hf,hl] with s hs h
  refine hs.trans_eq ?_
  change (d s) ⬝ᵥ (v s) = (l s) ⬝ᵥ (P.charge a (u s) (d s))
  rw [← he,h,mulVec_transpose,dotProduct_mulVec]

end Chart

end RA18.Weight.Excess
