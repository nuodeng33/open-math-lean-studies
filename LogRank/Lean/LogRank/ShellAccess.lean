module

public import LogRank.ShellFloor
public import LogRank.ShellNoise
public import LogRank.LayersAll

/-! No restrictions on marker degree or input dimension, even with mean-square errors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Real
open scoped Classical
open Matrix Fork Halo Layers LogRankConjecture
variable {X Y I J : Type} {n d r k m : ℕ} {f : X → Y → Bool}
variable {a b s t : ℝ}

variable [Fintype I] [Fintype J] {ε : ℝ}

def query (z : Points r → I → ℝ) (u : Points r → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (ε : ℝ) : Prop :=
  ∀ j, (∑ i, (let v := L j *ᵥ z i - (if i j = 0 then (1:ℝ) else -1) • u i
    v ⬝ᵥ v)) ≤ ε^2 * Fintype.card (Points r)

theorem trace_limit (z : Points r → I → ℝ) (u : Points r → J → ℝ)
    (hz : ∀ i, z i ⬝ᵥ z i ≤ 1) (hu : ∀ i, u i ⬝ᵥ u i = 1) (ha : 0 < a) (ht : 0 ≤ t)
    (hh : ∀ B C : Matrix (Points r) (Points r) ℝ,
      B.PosSemidef → B*B = Matrix.of u * (Matrix.of u)ᵀ →
      C.PosSemidef → C*C = a • (Matrix.of z * (Matrix.of z)ᵀ) →
      t * (r : ℝ) * Fintype.card (Points r) ≤ (C * totalTwist B).trace)
    (hk : 0 < k) (hr : 2*k ≤ r) (hb : 80 * (k:ℝ) * a ≤ t^2 * r) :
    ((5:ℝ) * r / (2*k))^k ≤ (Matrix.of u).rank := by
  obtain ⟨B,hB,eB⟩ := Angle.root_exists (gram (Matrix.of u))
  obtain ⟨C,hC,eC⟩ := Angle.root_exists ((gram (Matrix.of z)).smul ha.le)
  have hm : Angle.mass C ≤ a * Fintype.card (Points r) := by
    rw [Angle.mass,Angle.sym hC,eC,trace_smul,smul_eq_mul]
    apply mul_le_mul_of_nonneg_left _ ha.le
    apply le_trans (b := ∑ _ : Points r, (1 : ℝ))
    · exact sum_le_sum fun i _ => hz i
    simp
  obtain ⟨w,hw,hs,hf,hn,hc⟩ := affinity_bounds hB eB hu hm ht (hh B C hB eB hC eC)
  rw [rank_self_mul_transpose] at hn
  apply mass_floor hw hs hf hn hk hr
  apply le_of_mul_le_mul_left _ ha
  exact le_trans (le_of_eq (by ring)) ((mul_le_mul_of_nonneg_right hb
    (Nat.cast_nonneg (α := ℝ) r)).trans (by rw [mul_assoc, ← sq, ← mul_pow]; exact hc))

theorem noise_limit (z : Points r → I → ℝ) (u : Points r → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hz : ∀ i, z i ⬝ᵥ z i ≤ 1)
    (hu : ∀ i, u i ⬝ᵥ u i = 1) (ha : 0 < a)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (he : 0 ≤ ε) (he' : ε ≤ 1/2) (herr : query z u L ε)
    (hk : 0 < k) (hr : 2*k ≤ r) (hb : 80 * (k:ℝ) * a ≤ (1-ε)^2 * r) :
    ((5:ℝ) * r / (2*k))^k ≤ (Matrix.of u).rank :=
  trace_limit z u hz hu ha (by linarith : 0 ≤ 1-ε)
    (fun _ _ hB eB hC eC => noise_trace z u L hB eB hC eC hu hl he he' herr) hk hr hb

theorem noise_all (z : Points r → I → ℝ) (u : Points r → J → ℝ)
    (L : Fin r → Matrix J I ℝ) (hz : ∀ i, z i ⬝ᵥ z i ≤ 1)
    (hu : ∀ i, u i ⬝ᵥ u i = 1) (ha : 0 < a)
    (hl : ∀ j v, (L j *ᵥ v) ⬝ᵥ (L j *ᵥ v) ≤ a * (v ⬝ᵥ v))
    (he : 0 ≤ ε) (he' : ε < 1) (herr : query z u L ε)
    (hk : 0 < k) (hr : 2*k ≤ r) (hb : 80 * (k:ℝ) * a ≤ (1-ε)^3 * r) :
    ((5:ℝ) * r / (2*k))^k ≤ (Matrix.of u).rank := by
  have hx := sub_nonneg.mpr he'.le
  apply trace_limit z u hz hu ha (mul_nonneg hx (sqrt_nonneg _))
    (fun _ _ hB eB hC eC => noise_trace_full z u L hB eB hC eC hu hl he he' herr) hk hr
  rwa [mul_pow,sq_sqrt hx,← pow_succ]

end LogRank.Shell
