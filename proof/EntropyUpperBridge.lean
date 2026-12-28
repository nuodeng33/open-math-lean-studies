module
public import EntropyUpperWindow
@[expose] public section
namespace StructureCompetition.Angular.WeightedCube
open Finset Real
noncomputable section

def upperCostConstant (D : ℝ) : ℝ := log (2*(upperJBound D:ℝ)+1)+upperShellLoss D

/-- Scalar content of (4) ⇒ (1), retaining integer ceiling and the exact shell. -/
theorem ceil_shell_entropy_nats {D : ℝ} (hp : 0<D) (hh : D<1/2) {s : ℕ} (hs : 0<s)
    (hn : 2≤D*s) :
    let k := ⌊D*s⌋₊
    let m := shellJ (shellDelta s k)*s
    log (⌈2*(m:ℝ)*(2:ℝ)^s/(s.choose k:ℝ)⌉₊ : ℝ) ≤
      s*(log 2-binEntropy D)+(3/2)*log s+upperCostConstant D := by
  let k:=⌊D*s⌋₊
  let J:=shellJ (shellDelta s k)
  let m:=J*s
  let B:ℝ:=s.choose k
  let A:ℝ:=2*(upperJBound D:ℝ)+1
  let x := 2*(m:ℝ)*(2:ℝ)^s/B
  change log (⌈x⌉₊:ℝ) ≤ _
  have hs' : (0:ℝ)<s := by exact_mod_cast hs
  have he : (k:ℝ) ≤ D*s := Nat.floor_le (by positivity)
  have near : D*s < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : 0<k := by exact_mod_cast (show (0:ℝ)<k by linarith)
  have ds : D*s < s/2 := by nlinarith only [mul_lt_mul_of_pos_right hh hs']
  have hks : k<s := by exact_mod_cast (show (k:ℝ)<s by linarith)
  have hl : D/2≤(k:ℝ)/s := (le_div_iff₀ hs').mpr (by linarith)
  have hu : (k:ℝ)/s≤D := (div_le_iff₀ hs').mpr he
  have hb : 0<B := Nat.cast_pos.mpr (Nat.choose_pos hks.le)
  have hB : B≤(2:ℝ)^s := by dsimp only [B];exact_mod_cast Nat.choose_le_two_pow s k
  have ha : 0<A := by dsimp [A];positivity
  have hbnd := log_shell_lower hp hh hk hks hl hu near.le
  have hj : (J:ℝ)≤upperJBound D := by exact_mod_cast shellJ_bounded_D hp hh hs hl hu
  have δpos : 0<shellDelta s k := by unfold shellDelta;positivity
  have klein : shellDelta s k≤1 := by unfold shellDelta;apply (div_le_iff₀ (by positivity)).mpr;linarith
  have egt : 1<8/shellDelta s k := (lt_div_iff₀ δpos).mpr (by linarith)
  have jpos : 0<J := Nat.ceil_pos.mpr (mul_pos (by linarith : 0<8/shellDelta s k) (log_pos egt))
  have mp : 0<m := Nat.mul_pos jpos hs
  have xp : 0<x := by dsimp only [x];positivity
  have μ : (m:ℝ)=(J:ℝ)*s := Nat.cast_mul ..
  have hS : (1:ℝ)≤s := by exact_mod_cast hs
  have hpow : 0<(2:ℝ)^s := by positivity
  have cap : (⌈x⌉₊:ℝ)≤A*s*(2:ℝ)^s/B := by
    refine (Nat.ceil_lt_add_one xp.le).le.trans ?_
    dsimp only [x]
    rw [div_add_one hb.ne']
    apply (div_le_div_iff_of_pos_right hb).mpr
    rw [μ]
    have hJS:=mul_le_mul_of_nonneg_right hj hs'.le
    have hJS' := mul_le_mul_of_nonneg_right hJS hpow.le
    have hBS := (mul_le_mul_of_nonneg_right hS hpow.le)
    dsimp only [A];nlinarith only [hB,hJS',hBS]
  have hlog := log_le_log (Nat.cast_pos.mpr (Nat.ceil_pos.mpr xp)) cap
  rw [log_div (by positivity) hb.ne',log_mul (by positivity) hpow.ne',log_mul ha.ne' hs'.ne',log_pow] at hlog
  change _ ≤ s*(log 2-binEntropy D)+(3/2)*log s+(log A+upperShellLoss D)
  change _ ≤ log B at hbnd
  nlinarith only [hlog,hbnd]

theorem entropy_upper_of_finite {D : ℝ} (hp : 0<D) (hh : D<1/2)
    (hfinite : ∀ (s:ℕ) (hs:0<s), 0<⌊D*s⌋₊ →
      let k := ⌊D*s⌋₊
      let m:= shellJ (shellDelta s k)*s
      K s D hs hp.le ≤ ⌈2*(m:ℝ)*(2:ℝ)^s/(s.choose k:ℝ)⌉₊) :
    ∀ s : ℕ, ⌈2/D⌉₊≤s → ∀hs:0<s,
      bits (K s D hs hp.le) ≤ s*(1-entropyBits D)+(3/2)*bits s+upperCostConstant D/log 2 := by
  intro s hn hs
  have hN : (⌈2/D⌉₊:ℝ) ≤ s := by exact_mod_cast hn
  have hDs := (div_le_iff₀ hp).mp ((Nat.le_ceil (2/D)).trans hN)
  have hsD : 2≤D*s := by linarith
  have hr : 0<⌊D*s⌋₊ := by exact_mod_cast (show (0:ℝ)<⌊D*s⌋₊ by linarith [Nat.lt_floor_add_one (D*s)])
  have hle := hfinite s hs hr
  have H := ceil_shell_entropy_nats hp hh hs hsD
  have hK : 0<(K s D hs hp.le:ℝ) := Nat.cast_pos.mpr (K_positive hs hp.le)
  have LH := (log_le_log hK (Nat.cast_le.mpr hle)).trans H
  have h2 : 0<log 2 := log_pos (by norm_num)
  unfold bits entropyBits
  apply (div_le_iff₀ h2).mpr
  field_simp
  linarith
#print axioms ceil_shell_entropy_nats
#print axioms entropy_upper_of_finite
end
end StructureCompetition.Angular.WeightedCube
