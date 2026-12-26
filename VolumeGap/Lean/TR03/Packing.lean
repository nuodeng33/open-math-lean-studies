module

public import TR03.CofSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Cof
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P Q : Sq ι} {C : Finset ι} {r : ℕ}
  {i : ι}

/-! A rank-dependent inequality for the cofactor array.
An extremizing projection supplies a stationary constraint at each index. -/

theorem base (ι : Type) [Fintype ι] [DecidableEq ι] : Bound ι 0 1 := by
  intro P _ _ v
  have he : layer 1 P = ∑ i, minor P {i} ^ 2 := by
    rw [layer,powersetCard_one,sum_map]
    rfl
  have hg : total 0 P v = (∑ i, v i * minor P {i})^2 := by
    simp [total,form,col]
  rw [hg,he,one_mul,mul_comm]
  exact sum_mul_sq_le_sq_mul_sq _ v (fun i => minor P {i})

theorem restrict_cost {d : ℕ} {v : ι → ℝ} {t : ℝ}
    (ih : Bound ι d (((d:ℝ)+3)/3)) (h : Projection P)
    (ht : P.trace = ((d+1:ℕ):ℝ)+1)
    (hq : Projection Q)
    (hfix : ∀ x, P *ᵥ x = x → Q *ᵥ (fun j => (x j)^2) = (fun j => (x j)^2))
    (hv : normSq v = 1) (hp : 0 < t) (he : total (d+1) P v = t * layer (d+2) P)
    (hb : Bound ι (d+1) t) (i : ι) (z : ℝ) :
    (3*t)*(energy (d+2) P i-layer (d+2) P*v i^2) ≤
      ((d:ℝ)+2+1)*energy (d+2) P i*(1-2*z*v i+z^2*Q i i) := by
  have hf := mass_positive (r := d+2) h (by rw [Nat.cast_succ,ht])
  by_cases hc : minor P {i} = 0
  · rw [energy_zero h hc,mul_zero,zero_mul,zero_sub]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (neg_nonpos.mpr (by positivity))
  have hv' := fixed_at_max h ht hq hfix hv hp he hb
  have hh := stationary h ht hv he hb i
  rw [← total_fixed h ht hfix i v z,local_cut h hc,energy_cut h hc] at hh
  have hu := ih _ (residual_data h hc).1 (by
    rw [residual_trace h hc,ht,Nat.cast_succ,card_singleton,Nat.cast_one];ring) (v-z • Q i)
  rw [norm_adjust hq hv hv' i z] at hu
  rw [energy_cut h hc]
  linarith only [hh,mul_le_mul_of_nonneg_left hu (sq_nonneg (minor P {i}))]

/-- All-rank cofactor packing over a fixed real coordinate set.
Here d counts the fixed prefix, so the projection has trace d+1. -/
theorem packing (ι : Type) [Fintype ι] [DecidableEq ι] (d : ℕ) :
    Bound ι d (((d:ℝ)+3)/3) := by
  induction d with
  | zero => simpa using base ι
  | succ d ih =>
    by_contra hx
    obtain ⟨P,v,t,h,ht,hl,hv,he,hb⟩ := maximum (by positivity) hx
    have ht' : P.trace = ((d+2:ℕ):ℝ) := by rwa [Nat.cast_succ]
    obtain ⟨Q,hq,hd,hfix⟩ := quadratic_support h ht'
    have hu : (d:ℝ)+2+2 < 3*t := by
      rw [Nat.cast_succ] at hl
      linarith
    rw [Nat.cast_add,Nat.cast_ofNat] at hd
    have hm := energy_sum P (d+2)
    rw [Nat.cast_add,Nat.cast_ofNat] at hm
    exact sum_test (by linarith only [Nat.cast_nonneg (α := ℝ) d] : 1 < (d:ℝ)+2)
      hu (mass_positive h ht') (energy_nn P (d+2)) (fun i => hq.diag_nn i)
      hm hv hd (restrict_cost ih h ht hq hfix hv (by linarith) he hb)

theorem layer_bound {d : ℕ} (hd : 1 ≤ d) (h : Projection P) (ht : P.trace = (d:ℝ)) :
    3*layer (d-1) P ≤ (Fintype.card ι : ℝ)*(d+2:ℝ)*layer d P := by
  cases d with
  | zero => omega
  | succ d =>
    have he : P.trace = (d:ℝ)+1 := by simpa using ht
    have hu := packing ι d P h he (fun _ => 1)
    have hv : normSq (fun _ : ι => 1) = Fintype.card ι := by simp [normSq]
    rw [total_ones h he,hv] at hu
    rw [Nat.succ_sub_one,Nat.cast_succ]
    linarith only [hu]

end TR03.Cof
