module

public import LogRank.JetRankFree

/-! A simultaneous append whose room and entropy costs only involve the span of the input coefficients. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

open Real
variable {X Y I : Type} [Fintype Z] [Fintype I] {r n : ℕ}

theorem listRank_spun (M : Y → Matrix (Key Z d) (Key Z d × I) ℝ) :
    listRank (fun y => flat (spun (M y))) ≤ listRank (fun y => flat (M y)) :=
  listRank_reindex (fun u : Key Z d × (Key Z d × I) => (u.2.1,u.1,u.2.2))
    (fun y => flat (M y))

theorem listRank_sample (z : X → Z → ℝ) (x : X) (P : Y → Matrix (Key Z d) I ℝ) :
    listRank (fun y => flat (advSample z x (P y))) ≤ listRank (fun y => flat (P y)) := by
  have h := listRank_smul (fun _ : Y => ((2:ℝ)^d)⁻¹)
    (fun y => flat (F z x * spun (spread (P y))))
  exact h.trans ((listRank_matrix (F z x) (fun y => spun (spread (P y)))).trans
    ((listRank_spun (fun y => spread (P y))).trans (listRank_spread P)))

theorem advance_rank (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (hd : RankRoom r n)
    (hr : ∀ x, listRank (fun y => flat (P x y)) ≤ r)
    (hT : ∀ x, (T x).Nonempty) (hp : ∀ x y, Angle.mass (P x y) ≤ 1)
    (he : ∀ x y, E (d := d) z x * P x y = 0) :
    ∃ R : X → Matrix (Key Z d) (Key Z d) ℝ, (∀ x, Angle.mass (R x) ≤ 1) ∧
      ∃ U : X → Finset Y, ∀ x, U x ⊆ T x ∧ (U x).Nonempty ∧
      log (((T x).card:ℝ) / (U x).card) ≤ 1 + (n:ℝ)^64 * log ((r:ℝ)+1) ∧
      ∀ y ∈ U x, opLE (F (d := d) z x * spun (B z R ((n:ℝ)^32) x * spread (P x y))) ((2:ℝ)^d / n) := by
  have hstart (x : X) :=
    crossed_contraction_rank (fun y => advSample z x (P x y)) hd (hT x)
      (fun y => (adv_sample_mass _ _ _).trans (hp x y)) ((listRank_sample z x (P x)).trans (hr x))
  choose V hs R hv hR hc hcross using hstart
  refine ⟨R,hR,?_⟩
  let C := B z R ((n:ℝ)^32)
  have hh (x : X) : (V x).card ≤
      2 * (small (V x) (fun y => advSample z x (P x y)) (stack (C x) I) (n:ℝ)⁻¹).card := by
    have hC : Contractive (C x) := B_contractive _ _ _ _
    exact hcross x (Key (W Z d) d × I) (Key Z d × I)
      (advBlock (advBase z x (C x)) I) (stack (C x) I)
      (adv_block_short (adv_base_short z x hC) I) (hC.stack I)
      (fun y => flat (P x y)) (fun y _ => (flat_mass _).trans_le (hp x y))
      (fun y _ => adv_fit z x (C x) (P x y) (he x y))
      (fun w hw => adv_probe z R x hd.1 w hw)
  choose U hU using fun x =>
    adv_retain z x (P x) (C x) (hT x) (hs x) (hv x) (hc x) (hh x)
  exact ⟨U,hU⟩

end LogRank.Jet
