module

public import LogRank.PulseInverse
public import LogRank.PulseCost

/-! Regularization inside a supplied set and a lower bound for the joint test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Pulse

open Finset Real Matrix Jet Moment
open scoped Classical
variable {K g d e r t u m : ℕ}

variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ} {U V : Finset Y}
    {v : Y → H → ℝ} {w : Y → L → ℝ}
    {B : Y → Matrix H L ℝ} {c : Y → Z → ℝ}

theorem restrict_regular {p : ℝ} (hp : 1 < p) (hu : U.Nonempty)
    (hv : ∀ i ∈ U, v i ⬝ᵥ v i = 1) :
    ∃ V ⊆ U, log ((U.card:ℝ)/V.card) ≤ p * log ((Fintype.card H:ℝ)+1) ∧
      Regular p v V := by
  let y (i : Y) := if i ∈ U then v i else 0
  have h (i : Y) : y i ⬝ᵥ y i ≤ 1 := by
    unfold y
    split
    · rename_i hi
      exact (hv i hi).le
    simp
  obtain ⟨V,hs,hc,hh⟩ := sample_regular hp hu h
  refine ⟨V,hs,hc,hh.1,?_⟩
  intro J _ A hA W hw hn
  have he (i : Y) (hi : i ∈ V) : test A (v i) = test A (y i) := by
    simp only [y,ite_eq_left (hs hi)]
  rw [avg_congr (fun i hi => he i (hw hi)),avg_congr he]
  exact hh.2 A hA W hw hn

theorem retain (h : Budget d e g K) (hs : Frost.Scale d (index d e) t)
    (h₁ : t^30 ≤ K) (h₂ : t^d ≤ K^3300)
    (hd : K^(e+3000) ≤ t^(index d e))
    (hr : Fintype.card H ≤ K^(e+3000)) (hz : Fintype.card Z ≤ K^(e+3000))
    (hU : U.Nonempty) (hQ : Contractive Q)
    (hv : ∀ i ∈ U, v i ⬝ᵥ v i = 1) (hw : ∀ i ∈ U, w i ⬝ᵥ w i = 1)
    (ha : ∀ i ∈ U, (B i)ᵀ *ᵥ v i = w i)
    (hb : ∀ i ∈ U, opLE (B i) 2)
    (hc : ∀ i ∈ U, c i ⬝ᵥ c i ≤ ((t^d:ℕ):ℝ)^2)
    (hf : ∀ i ∈ U, flat (B i) = Qᵀ *ᵥ c i) :
    ∃ V ⊆ U, V.Nonempty ∧ log ((U.card:ℝ)/V.card) ≤ (K:ℝ)^27000 ∧
      ((t:ℝ)^(2*d+30))⁻¹ / 2 ≤
        avg V (fun i => avg V (fun j => test Q (tens (v i) (w j)))) := by
  have ht : 1 < t := by have := (Aim.base_room hs).large; omega
  have hk : (1:ℝ) < (t:ℝ)^(4*d+16) := one_lt_pow₀ (by exact_mod_cast ht) (by omega)
  obtain ⟨V,hV,hc',hV'⟩ := restrict_regular hk hU hv
  refine ⟨V,hV,hV'.1,hc'.trans (retain_cost h hs.pos h₁ h₂ hr),?_⟩
  exact inverse hs (hr.trans hd) (hz.trans hd) hV' hQ
    (fun i hi => hv i (hV hi)) (fun i hi => hw i (hV hi))
    (fun i hi => ha i (hV hi)) (fun i hi => hb i (hV hi))
    (fun i hi => hc i (hV hi)) (fun i hi => hf i (hV hi))

end LogRank.Pulse
