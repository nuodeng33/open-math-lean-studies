module

public import LogRank.JetDampFit

/-! One simultaneous degree-independent step with an intrinsic rank budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment Real
variable {X Y Z I L : Type} [Fintype Z] [Fintype I] {d r n : ℕ}

private theorem damp_retain [Fintype L] (z : X → Z → ℝ) (x : X)
    (P : Y → Matrix (Key Z d) I ℝ) (C : Matrix L (Key Z d) ℝ)
    {T V : Finset Y} {c : ℝ} (ht : T.Nonempty) (hs : V ⊆ T)
    (hv : V.Nonempty) (hc : log ((T.card:ℝ) / V.card) ≤ c)
    (hh : V.card ≤ 2 * (small V (fun y => dampSample z x (P y)) (stack C I) (n:ℝ)⁻¹).card) :
    ∃ U ⊆ T, U.Nonempty ∧ log ((T.card:ℝ) / U.card) ≤ 1 + c ∧
      ∀ y ∈ U, opLE (F ((2:ℝ) • z) x * spun (C * spread (damp Z d 2 * P y))) (n:ℝ)⁻¹ := by
  classical
  let U := small V (fun y => dampSample z x (P y)) (stack C I) (n:ℝ)⁻¹
  change V.card ≤ 2 * U.card at hh
  have hu : U.Nonempty := Finset.card_pos.mp (by have := hv.card_pos; omega)
  have hus : U ⊆ V := fun _ hy => (mem_filter.mp hy).1
  refine ⟨U,hus.trans hs,hu,adv_log_half ht hv hu hh hc,?_⟩
  intro y hy
  have he : opLE (dampSample z x (P y) * (stack C I)ᵀ) (n:ℝ)⁻¹ := (mem_filter.mp hy).2
  rwa [damp_sample_stack] at he

theorem damp_advance_rank (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (hd : RankRoom r n)
    (hr : ∀ x, listRank (fun y => flat (P x y)) ≤ r)
    (hT : ∀ x, (T x).Nonempty) (hp : ∀ x y, Angle.mass (P x y) ≤ 1)
    (he : ∀ x y, E (d := d) z x * P x y = 0) :
    ∃ R : X → Matrix (Key Z d) (Key Z d) ℝ, (∀ x, Angle.mass (R x) ≤ 1) ∧
      ∃ U : X → Finset Y, ∀ x, U x ⊆ T x ∧ (U x).Nonempty ∧
      log (((T x).card:ℝ) / (U x).card) ≤ 1 + (n:ℝ)^64 * log ((r:ℝ)+1) ∧
      ∀ y ∈ U x, opLE (F ((2:ℝ) • z) x *
        spun (B ((2:ℝ) • z) R ((n:ℝ)^32) x * spread (damp Z d 2 * P x y))) (n:ℝ)⁻¹ := by
  have hstart (x : X) :=
    crossed_contraction_rank (fun y => dampSample z x (P x y)) hd (hT x)
      (fun y => (damp_sample_mass _ _ _).trans (hp x y))
      ((listRank_damp_sample z x (P x)).trans (hr x))
  choose V hs R hv hR hc hcross using hstart
  refine ⟨R,hR,?_⟩
  let C := B ((2:ℝ) • z) R ((n:ℝ)^32)
  have hh (x : X) : (V x).card ≤
      2 * (small (V x) (fun y => dampSample z x (P x y)) (stack (C x) I) (n:ℝ)⁻¹).card := by
    have hC : Contractive (C x) := B_contractive _ _ _ _
    exact hcross x (Key (W Z d) d × I) (Key Z d × I)
      (advBlock (dampBase z x (C x)) I) (stack (C x) I)
      (adv_block_short (damp_base_short z x hC) I) (hC.stack I)
      (fun y => flat (P x y)) (fun y _ => (flat_mass _).trans_le (hp x y))
      (fun y _ => damp_fit z x (C x) (P x y) (he x y))
      (fun w hw => damp_probe z R x hd.1 w hw)
  choose U hU using fun x =>
    damp_retain z x (P x) (C x) (hT x) (hs x) (hv x) (hc x) (hh x)
  exact ⟨U,hU⟩

end LogRank.Jet
