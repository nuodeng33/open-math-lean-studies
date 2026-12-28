module

public import LogRank.PanelProtocol
public import LogRank.ChargeMenus

/-! A menu for either color alone yields an exact deterministic
protocol. Conversely if the communication bound fails, every
color has an observed gap at the smaller budget. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Panels

open Finset LogRankConjecture
variable {X Y I Z : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h s t : ℕ}

open StructureCompetition
variable [Fintype X] [Fintype Y]
    {S : I → Set ℝ} {T : Set ℝ} {δ e : ℝ}

def price (r h : ℕ) := (h+2)*height r+2

theorem one_menu (hm : MenuBound f b (2^h)) :
    Computes f (price (bitMatrix f).rank h) :=
  one_cover ((covers_iff_menu f b (Nat.two_pow_pos _)).mpr hm)

theorem change_color (hm : MenuBound f b (2^h)) (c : Bool) :
    MenuBound f c (2^price (bitMatrix f).rank h) :=
  (covers_iff_menu _ _ (Nat.two_pow_pos _)).mp ((one_menu hm).covers c)

theorem one_observation [Finite I] [Nonempty I] (obs : MenuObservation f b S T δ)
    (he : e+2*δ < 1) (hw : W S T (2^h) ≤ e) :
    Computes f (price (bitMatrix f).rank h) :=
  one_cover (obs.decode (Nat.two_pow_pos _) he hw)

theorem gap_each [Finite I] [Nonempty I] (obs : MenuObservation f b S T δ)
    (hh : price (bitMatrix f).rank h < detCommComplexity f) :
    1-2*δ ≤ W S T (2^h) ∧ 1-4*δ ≤ W S T (2^h) - W_inf S T ∧ 1-4*δ ≤ Gamma S T :=
  obs.gap (Nat.two_pow_pos _) (fun hc => hh.not_ge (one_cover hc).cost_le)

theorem charge_each [Nonempty X] [Nonempty Y] (hm : MenuBound f b (2^h)) :
    Signal.Fits f (price (bitMatrix f).rank h) := Signal.fits_of_computes (one_menu hm)

theorem gap_of_charge [Finite I] [Nonempty I] [Nonempty X] [Nonempty Y]
    (obs : MenuObservation f b S T δ) (hn : ¬ Signal.Fits f (price (bitMatrix f).rank h)) :
    1-2*δ ≤ W S T (2^h) ∧ 1-4*δ ≤ W S T (2^h) - W_inf S T ∧ 1-4*δ ≤ Gamma S T :=
  obs.gap (Nat.two_pow_pos _) (fun hc => hn (Signal.fits_of_computes (one_cover hc)))

def EitherMenu :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    ∃ b, MenuBound f b (2^(A * height (bitMatrix f).rank ^ p))

theorem claim_iff_either : Claim ↔ EitherMenu := by
  constructor
  · intro h
    obtain ⟨A,p,he⟩ := claim_iff_menus.mp h
    exact ⟨A,p,fun X Y _ _ f => ⟨true,he X Y f true⟩⟩
  rintro ⟨A,p,he⟩
  apply claim_iff_polyCost.mpr
  refine ⟨A+4,p+1,fun X Y _ _ f => ?_⟩
  obtain ⟨b,hb⟩ := he X Y f
  apply (one_menu hb).weaken
  let z := height (bitMatrix f).rank
  have hu : 1 ≤ z^p := Nat.one_le_pow _ _ (height_pos _)
  have hz : 1 ≤ z := height_pos _
  change (A*z^p+2)*z+2 ≤ (A+4)*z^(p+1)
  rw [pow_succ]
  nlinarith only [hz,Nat.mul_le_mul_right z hu]

end LogRank.Panels
