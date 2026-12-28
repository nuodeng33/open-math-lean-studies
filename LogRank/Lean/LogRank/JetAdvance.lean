module

public import LogRank.JetAdvRetain

/-! A simultaneous append across all anchors, followed by conditional retention on each label set. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Real
variable {X Y I : Type} [Fintype Z] [Fintype I] {n : ℕ}

theorem advance (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (hn : 8 ≤ n)
    (hd : Compression.Room (Key Z d) (Key (W Z d) d × I) n)
    (hT : ∀ x, (T x).Nonempty) (hp : ∀ x y, Angle.mass (P x y) ≤ 1)
    (he : ∀ x y, E (d := d) z x * P x y = 0) :
    ∃ R : X → Matrix (Key Z d) (Key Z d) ℝ, (∀ x, Angle.mass (R x) ≤ 1) ∧
      ∃ U : X → Finset Y, ∀ x, U x ⊆ T x ∧ (U x).Nonempty ∧
      log (((T x).card:ℝ) / (U x).card) ≤
        1 + (n:ℝ)^64 * log ((Fintype.card (Key Z d):ℝ) * Fintype.card (Key Z d × I) + 1) ∧
      ∀ y ∈ U x, opLE (F (d := d) z x * spun (B z R ((n:ℝ)^32) x * spread (P x y))) ((2:ℝ)^d / n) := by
  have hstart (x : X) :=
    Compression.crossed_contraction (fun y => advSample z x (P x y)) hn (hT x)
      (fun y => (adv_sample_mass _ _ _).trans (hp x y))
  choose V hs R hv hr hc hcross using hstart
  refine ⟨R,hr,?_⟩
  let C := B z R ((n:ℝ)^32)
  have hh (x : X) : (V x).card ≤
      2 * (small (V x) (fun y => advSample z x (P x y)) (stack (C x) I) (n:ℝ)⁻¹).card := by
    have hC : Contractive (C x) := B_contractive _ _ _ _
    exact hcross x (Key (W Z d) d × I) (Key Z d × I) hd
      (advBlock (advBase z x (C x)) I) (stack (C x) I)
      (adv_block_short (adv_base_short z x hC) I) (hC.stack I) (fun y => flat (P x y))
      (fun y _ => (flat_mass _).trans_le (hp x y))
      (fun y _ => adv_fit z x (C x) (P x y) (he x y))
      (fun w hw => adv_probe z R x hn w hw)
  choose U hU using fun x =>
    adv_retain z x (P x) (C x) (hT x) (hs x) (hv x) (hc x) (hh x)
  exact ⟨U,hU⟩

end LogRank.Jet
