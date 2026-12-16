import ParityStroke

/-! Full negative mask on every low-excess orbit ending in the physical
    selected segment (4), at every negative readout including time zero. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Plane Mixed Real Filter
open scoped Topology

variable {η s ε : ℝ} {Y : ℕ → State} {U : Hidden}

theorem reduce_amplitude (hy : ToEnd η Y U) (hw : arc η U) (hl : localized 1 ε η Y U) (n : ℕ) :
    |a (Y (n+1))| ≤ 99997/100000*|a (Y n)| := by
  have h := (abs_le.mp (hl.2.2 n).2.2.2.2).2
  have hq := hw.2
  unfold L at hq
  have h1 : ratio Y n ≤ 99997/100000 := by norm_num at hq; linarith only [h,hq]
  exact (div_le_iff₀ (abs_pos.mpr (hy.2.1 n))).mp h1

theorem negative_mask_local (he : 0 < η) (hy : ToEnd η Y (terminal η s))
    (hw : arc η (terminal η s)) (hl : localized 1 ε η Y (terminal η s))
    (hc : ∀ n, chamber (unpack (Y n))) (n : ℕ) (hn : a (Y n) < 0) :
    live L (u (Y n)) = pattern Length827Bridge.full := by
  let P := fun k => a (Y k) < 0
  let z := fun k => transverse η (u (Y k))
  let r := fun k => |a (Y k)|
  have hpos (k : ℕ) (hk : P k) : 0 < a (Y (k+1)) :=
    (hl.1 k).mpr (not_lt.mpr (show a (Y k) < 0 from hk).le)
  have hp (k : ℕ) (hk : P k) : P (k+2) :=
    lt_of_le_of_ne (le_of_not_gt fun ht => (hl.1 (k+1)).mp ht (hpos k hk)) (hy.2.1 _)
  have hr : Tendsto r atTop (𝓝 0) := by simpa [r] using hy.2.2.2.1.abs
  have hg : Continuous (transverse η) := by unfold transverse;fun_prop
  have hz : Tendsto z atTop (𝓝 0) := by
    have h := (hg.tendsto _).comp hy.2.2.2.2
    rwa [show transverse η (terminal η s) = 0 by
      rw [terminal,transverse,lateral_ray,smul_zero]] at h
  have hw' (k : ℕ) : z (k+1) =
        z k + a (Y k) • push (tieMask η (Y k)) (unpack (Y k)) := by
    unfold z
    rw [hy.1,stroke he (hc k)]
  have hs (k : ℕ) (hk : P k) : PairStep (r k) (r (k+1)) (r (k+2)) (z k) (z (k+1)) (z (k+2)) := by
    refine ⟨abs_pos.mpr (hy.2.1 k),reduce_amplitude hy hw hl k,reduce_amplitude hy hw hl (k+1),
      tieMask η (Y k),tieMask η (Y (k+1)),_,_,realized _,realized _,(hc k).2 _,(hc (k+1)).2 _,?_,?_⟩
    · rw [hw' k,show r k = -a (Y k) from abs_of_neg hk,neg_smul]
      abel
    · rw [hw' (k+1),show r (k+1) = a (Y (k+1)) from abs_of_pos (hpos k hk),add_sub_cancel_left]
      rfl
  apply chamber_mask he (hc n)
  intro i hi _
  exact ⟨fun _ => guard_sign hp hr hz hs hn hi,fun _ => rfl⟩

theorem negative_mask :
    ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → ∀ A : ℝ, ∃ δ > (0:ℝ), ∀ (Y : ℕ → State) (s : ℝ),
      0 < s → ToEnd η Y (terminal η s) → arc η (terminal η s) → energy (unpack (Y 0)) ≤ A →
      energy (unpack (Y 0))-tRay η s < δ → ∀ n, a (Y n) < 0 →
        live L (u (Y n)) = pattern Length827Bridge.full := by
  filter_upwards [localization (d:=1) zero_lt_one le_rfl] with η hu
  intro he A
  obtain ⟨ε,hε,hc⟩ := chamber_tube he
  obtain ⟨δ,hd,hx⟩ := hu he A ε hε
  refine ⟨δ,hd,?_⟩
  intro Y s hs hy hw hi hz
  rw [← (terminal_spec he hs).2.2.2.1] at hz
  have hl := hx Y _ hy hw hi hz
  exact negative_mask_local he hy hw hl (fun n => hc _ hs hw _ (hl.2.2 n).1)

end MAIS.CoinLine.Parity.Original
