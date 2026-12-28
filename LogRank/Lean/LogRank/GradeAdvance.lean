module

public import LogRank.GradeProbe

/-! A simultaneous expansion with uniformly bounded probe support and cost. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Real
variable [Fintype Z] [Fintype I] (w : Z → ℕ) (G : ℕ) (γ β : ℝ)

private theorem retain [Fintype L] (z : X → Z → ℝ) (x : X)
    (P : Y → Matrix (Key Z d) I ℝ) (C : Matrix L (Key Z d) ℝ)
    {T V : Finset Y} {c : ℝ} (ht : T.Nonempty) (hs : V ⊆ T)
    (hv : V.Nonempty) (hc : log ((T.card:ℝ) / V.card) ≤ c)
    (hh : V.card ≤ 2 * (small V (fun y => sample w G z x γ β (P y)) (stack C I) (n:ℝ)⁻¹).card) :
    ∃ U ⊆ T, U.Nonempty ∧ log ((T.card:ℝ) / U.card) ≤ 1 + c ∧
      ∀ y ∈ U, opLE (F₀ (d := d) w G (γ • β • z) x * spun (C * divide γ β (P y))) (n:ℝ)⁻¹ := by
  classical
  let U := small V (fun y => sample w G z x γ β (P y)) (stack C I) (n:ℝ)⁻¹
  change V.card ≤ 2 * U.card at hh
  have hu : U.Nonempty := Finset.card_pos.mp (by have := hv.card_pos; omega)
  have hus : U ⊆ V := fun _ hy => (mem_filter.mp hy).1
  refine ⟨U,hus.trans hs,hu,adv_log_half ht hv hu hh hc,?_⟩
  intro y hy
  have he : opLE (sample w G z x γ β (P y) * (stack C I)ᵀ) (n:ℝ)⁻¹ := (mem_filter.mp hy).2
  rwa [sample_stack] at he

theorem advance (hw : RangeOK w G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (hd : RankRoom r n)
    (hr : ∀ x, listRank (fun y => flat (P x y)) ≤ r)
    (hT : ∀ x, (T x).Nonempty) (hp : ∀ x y, Angle.mass (P x y) ≤ 1)
    (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    ∃ R : X → Matrix (Key Z d) (Key Z d) ℝ, (∀ x, Angle.mass (R x) ≤ 1) ∧
      (∀ x i j, j ∉ cutSupport (Key Z d) (cutWidth r n) → R x i j = 0) ∧
      ∃ U : X → Finset Y, ∀ x, U x ⊆ T x ∧ (U x).Nonempty ∧
      log (((T x).card:ℝ) / (U x).card) ≤ 1 + (n:ℝ)^64 * log ((r:ℝ)+1) ∧
      ∀ y ∈ U x, opLE (F₀ (d := d) w G (γ • β • z) x *
        spun (transfer w G z γ β R (cutScale n) x * divide γ β (P x y))) (n:ℝ)⁻¹ := by
  have hstart (x : X) :=
    crossed_contraction_supported (fun y => sample w G z x γ β (P x y)) hd (hT x)
      (fun y => (sample_mass w G z x γ β hγ hβ _).trans (hp x y))
      ((sample_rank w G z x γ β (P x)).trans (hr x))
  choose V hs R hv hR hsub hc hcross using hstart
  refine ⟨R,hR,hsub,?_⟩
  let C := transfer w G z γ β R (cutScale n)
  have hh (x : X) : (V x).card ≤
      2 * (small (V x) (fun y => sample w G z x γ β (P x y)) (stack (C x) I) (n:ℝ)⁻¹).card := by
    have hC : Contractive (C x) := transfer_short w G z γ β R _ x
    exact hcross x (Key (W Z d) d × I) (Key Z d × I)
      (advBlock (base w G z x γ β (C x)) I) (stack (C x) I)
      (adv_block_short (base_short w G z x γ β hγ hβ hC) I) (hC.stack I)
      (fun y => flat (P x y)) (fun y _ => (flat_mass _).trans_le (hp x y))
      (fun y _ => sample_fit w G z x γ β (C x) (P x y) (he x y))
      (block_probe w G z γ β R _ x hw hγ hβ (by have hn : 0 < n := lt_of_lt_of_le (by decide) hd.1; unfold cutScale; positivity))
  choose U hU using fun x =>
    retain w G γ β z x (P x) (C x) (hT x) (hs x) (hv x) (hc x) (hh x)
  exact ⟨U,hU⟩

end LogRank.Grade
