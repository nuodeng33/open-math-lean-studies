module

public import RA18.MixtureTable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A sharp max-min identity at the first obstructed total price. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Mixture
open Matrix Finset Decoder
open scoped Classical
variable {n r : ℕ} {V : Frame n r} {w : Fin n → ℝ}


variable {ι : Type} [Fintype ι] {u : ι → ℝ} {A : Matrix ι (Fin r) ℝ}

/-- At the infimum, the endpoint still guarantees a weak winner. -/
theorem select_endpoint [NeZero n] (hm : Minimum A u) {B : Frame n r} (hi : Function.Injective B.mulVec)
    (hw : ∀ i, 0 < w i) (ht : (∑ i, w i) ≤ ∑ i, u i) : Selects B w := by
  by_contra hn
  obtain ⟨t,hp,hl,hc⟩ := lower_cut B w hn univ
  have ho : Obstructed B (fun i => t*w i) := by
    intro S hs
    have hh := hc S (mem_univ S) hs
    unfold Wins at hh
    push Not at hh
    obtain ⟨x,hx⟩ := hh
    have hg : gap B (fun i => t*w i) S x < 0 := sub_neg.mpr hx
    exact ⟨x,fun h0 => hg.ne (h0 ▸ gap_zero _ _ _),hg.le⟩
  have he := ht.trans (hm.least B _ hi (fun i => mul_pos hp (hw i)) ho)
  rw [← mul_sum] at he
  have hpos : 0 < ∑ i, w i := sum_pos (fun i _ => hw i) univ_nonempty
  exact (mul_lt_of_lt_one_left hpos hl).not_ge he

def rescale (V : Frame n r) (t : ℝ) := (Real.sqrt t)⁻¹ • V

theorem response (V : Frame n r) {t : ℝ} (ht : 0 < t) (x : Fin n → ℝ) :
    sq ((rescale V t)ᵀ *ᵥ x) = t⁻¹ * sq (Vᵀ *ᵥ x) := by
  rw [rescale,transpose_smul,smul_mulVec]
  simp only [sq,Pi.smul_apply,smul_eq_mul,mul_pow,inv_pow,Real.sq_sqrt ht.le,← mul_sum]

theorem minimax_lower [NeZero n] [Nonempty ι] (hm : Minimum A u) (hv : Vᵀ * V = 1) :
    Sharp (rescale V (∑ i, u i)) := by
  let t := ∑ i, u i
  have ht : 0 < t := sum_pos (fun i _ => hm.pos i) univ_nonempty
  intro d hp hd
  have hdt : ∑ i, t * d i ≤ t := by
    rw [← mul_sum]
    simpa using mul_le_mul_of_nonneg_left hd ht.le
  have hpos i := mul_pos ht (hp i)
  obtain ⟨J,hj⟩ := at_price hpos hv (fun _ hi => select_endpoint hm hi hpos hdt)
  refine ⟨J,fun x hx => ?_⟩
  rw [response V ht,le_inv_mul_iff₀ ht]
  simpa only [mul_assoc,← mul_sum] using hj x hx

/-- A single table at a minimizing isometry bounds every feasible law. -/
def Cap (V : Frame n r) (F : Table n r) (t : ℝ) : Prop :=
  ∀ (T : Finset (Choice n r)) (p : Choice n r → ℝ), (∀ J ∈ T, 0 ≤ p J) →
    (∀ i, ∑ J ∈ T, p J * F.f J i ^ 2 ≤ 1) → ∑ J ∈ T, p J * energy V F J ≤ t

theorem minimax_upper (hv : Vᵀ * V = 1) (hw : ∀ i, 0 < w i)
    (ho : Boundary V w) : ∃ F : Table n r, Cap V F (∑ i, w i) := by
  choose f hf hn he using weak_test hv hw ho
  let F : Table n r := ⟨f,hf,hn⟩
  refine ⟨F,fun T p hp hb => ?_⟩
  calc
    _ ≤ ∑ J ∈ T, p J * (∑ i, w i * f J i ^ 2) :=
      sum_le_sum fun J hJ => mul_le_mul_of_nonneg_left (he J) (hp J hJ)
    _ ≤ _ := by
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_le_sum fun i _ => ?_
      have hi := mul_le_mul_of_nonneg_left (hb i) (hw i).le
      rw [mul_one,mul_sum] at hi
      exact le_trans (sum_le_sum (fun J _ => (mul_left_comm _ _ _).le)) hi

end RA18.Weight.Mixture
