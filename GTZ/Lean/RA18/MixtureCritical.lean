module

public import RA18.MixtureLevel
public import RA18.MixtureMoment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The common level for all row counts is attained on one finite table. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ}


variable {t : ℝ} {F : Table n r}

/-- Reach a level by one mixture of at most n entries. Its diagonal cap is simultaneous. -/
def Reaches (V : Frame n r) (F : Table n r) (t : ℝ) : Prop :=
  ∃ (T : Finset (Choice n r)) (p : Choice n r → ℝ),
    T.card ≤ n ∧ (∀ J ∈ T, 0 < p J) ∧
    (∀ i, ∑ J ∈ T, p J * F.f J i ^ 2 ≤ 1) ∧ (∑ J ∈ T, p J * energy V F J) = t

theorem reaches_iff (ht : 0 < t) :
    Reaches V F t ↔ Short (rescale V t) F := by
  have hv (T : Finset (Choice n r)) (p : Choice n r → ℝ) :
      ∑ J ∈ T, p J * energy (rescale V t) F J =
        t⁻¹ * (∑ J ∈ T, p J * energy V F J) := by
    rw [mul_sum]
    refine sum_congr rfl fun J _ => ?_
    rw [energy,response V ht,mul_left_comm]
    rfl
  constructor
  · rintro ⟨T,p,hc,hp,hb,he⟩
    exact ⟨T,p,hc,hp,by rw [hv,he,inv_mul_cancel₀ ht.ne'],hb⟩
  rintro ⟨T,p,hc,hp,he,hb⟩
  rw [hv,inv_mul_eq_div,div_eq_iff ht.ne',one_mul] at he
  exact ⟨T,p,hc,hp,hb,he⟩

theorem single [NeZero n] (ht : 0 < t) :
    Reaches V F t ↔ Correlation (rescale V t) F :=
  (reaches_iff ht).trans ⟨Short.correlation,fun h => short_of_paid h.paid⟩

theorem level [NeZero n] (ht : 0 < t) :
    (∀ F : Table n r, Reaches V F t) ↔
      ∀ F : Table n r, Correlation (rescale V t) F := by
  refine ⟨fun h F => ((reaches_iff ht).mp (h F)).correlation,fun h F => ?_⟩
  exact (reaches_iff ht).mpr (short (sharp_iff.mpr h) F)

theorem Cap.blocks (hc : Cap V F t) {b : ℝ} (hb : t < b) : ¬ Reaches V F b := by
  rintro ⟨T,p,_,hp,hv,he⟩
  exact hb.not_ge (he ▸ hc T p (fun J hJ => (hp J hJ).le) hv)

def Guarantee (r : ℕ) (t : ℝ) : Prop :=
  ∀ (k : ℕ) [NeZero k] (U : Frame k r), Uᵀ * U = 1 →
    ∀ G : Table k r, Reaches U G t

theorem guarantee {A : Frame n r} [NeZero n] (hm : Minimum A w) :
    Guarantee r (∑ i, w i) := by
  have ht := sum_pos (s := univ) (fun i _ => hm.pos i) univ_nonempty
  intro k _ U hu G
  exact (reaches_iff ht).mpr (short (minimax_lower hm hu) G)

theorem critical {A : Frame n r} [NeZero n] (hm : Minimum A w)
    (hv : Vᵀ * V = 1) (ho : Boundary V w) :
    Guarantee r (∑ i, w i) ∧
    (∃ F, Cap V F (∑ i, w i)) ∧
    ∀ b : ℝ, 0 < b →
      ((∀ F : Table n r, Correlation (rescale V b) F) ↔ b ≤ ∑ i, w i) := by
  have hg := guarantee hm
  obtain ⟨G,hG⟩ := minimax_upper hv hm.pos ho
  refine ⟨hg,⟨G,hG⟩,fun b hb => ⟨fun h => ?_,fun bh => ?_⟩⟩
  · exact le_of_not_gt fun hlt => hG.blocks hlt ((level hb).mpr h G)
  apply sharp_iff.mp
  intro d hp hd
  have hdt : ∑ i, b * d i ≤ ∑ i, w i := by
    rw [← mul_sum]
    exact le_trans (by simpa using mul_le_mul_of_nonneg_left hd hb.le : b * ∑ i, d i ≤ b) bh
  have hpos i := mul_pos hb (hp i)
  obtain ⟨J,hj⟩ := at_price hpos hv (fun _ hi => select_endpoint hm hi hpos hdt)
  refine ⟨J,fun x hx => ?_⟩
  rw [response V hb,le_inv_mul_iff₀ hb]
  simpa only [mul_assoc,← mul_sum] using hj x hx

end RA18.Weight.Mixture
