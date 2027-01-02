module

public import LogRank.DriftStep
public import LogRank.DriftCut

/-! Select the common finite probe before any subsequent contraction, with costs for width, retained labels and energy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

variable {P : X → Y → Matrix (Key Z d) I ℝ} {R : X → Op Z d}
    {T V₀ : X → Finset Y} {F : X → Y → Matrix (Key Z d) H ℝ}

variable {q r₀ e t p K g m W₀ : ℕ} {ω : ℝ}

open PrismSweep

structure Ready (r₀ W₀ b : ℕ) (S τ ξ : ℝ) : Prop where
  pos : 0 < S
  budget : ∃ K e q r m p t g d₀ : ℕ, ∃ ω : ℝ,
    2^256 ≤ K ∧ e^8 ≤ K ∧ Pulse.Budget d₀ e g K ∧
    Room K e q r m p t ∧ 0 < ω ∧ r₀ ≤ r ∧
    ((r₀:ℝ)/ω^2)^2 ≤ (r:ℝ) ∧ width r m t ≤ W₀ ∧
    3 + fee K m t * log (2*(r:ℝ)+1) ≤ (b:ℝ)^131 ∧
    S = scale m t ∧ τ = ((t^m:ℕ):ℝ)⁻¹ ∧ ξ = 2/(K:ℝ)^1200+ω

theorem quarter {T V U : Finset Y} (ht : T.Nonempty) (hv : V.Nonempty)
    (hu : U.Nonempty) (hh : V.card ≤ 4 * U.card) {c : ℝ}
    (hc : log ((T.card:ℝ) / V.card) ≤ c) :
    log ((T.card:ℝ) / U.card) ≤ 3 + c := by
  have ha : (V.card:ℝ) / U.card ≤ 4 := by
    rw [div_le_iff₀ (card_real hu)]
    exact_mod_cast hh
  have hb : log ((V.card:ℝ) / U.card) ≤ 3 :=
    (log_le_sub_one_of_pos (div_pos (card_real hv) (card_real hu))).trans (by linarith only [ha])
  rw [log_div (card_real ht).ne' (card_real hu).ne']
  rw [log_div (card_real ht).ne' (card_real hv).ne'] at hc
  rw [log_div (card_real hv).ne' (card_real hu).ne'] at hb
  linarith only [hc,hb]

theorem Ready.select (h : Ready r₀ W₀ b S τ ξ)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hB : 2 ≤ B)
    (hz : Width B c w z) (hwid : W₀ ≤ B^k)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (hr : spanBound P r₀) (ht : ∀ x, (T x).Nonempty)
    (hp : ∀ x y, Angle.mass (P x y) ≤ 1)
    (hf : ∀ x y, Angle.mass (F x y) ≤ 1)
    (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    ∃ R : X → Op Z d, (∀ x, Angle.mass (R x) ≤ 1) ∧
      Width B (c+k+6) (Grade.next w G) (enlarge w G z γ β R S) ∧
      ∃ U, Ribbon.Counts b 1 T U ∧ Shows w G z γ β S R P F U τ ξ := by
  have hS := h.pos
  obtain ⟨K,e,q,r,m,p,t,g,d₀,ω,hK,he₁,hb,hroom,hω,hr₀,hw₀,hwidth,hcost,rfl,rfl,rfl⟩ :=
    h.budget
  have hstart (x : X) :=
    DriftCut.supported (fun y => sample w G z x γ β (P x y)) (F x)
      hK he₁ hb hroom hω hr₀ hw₀ (ht x)
      (fun y => (sample_mass w G z x γ β hγ hβ _).trans (hp x y))
      (hf x) ((sample_rank w G z x γ β (P x)).trans (hr x))
  choose V hs R hv hR hsub hc hcross using hstart
  let C := Grade.transfer w G z γ β R (scale m t)
  let A := fun x y => sample w G z x γ β (P x y) * (stack (C x) I)ᵀ
  let U := fun x => (V x).filter (fun y =>
    opLE (A x y) ((t^m:ℕ):ℝ)⁻¹ ∧ opLE ((F x y)ᵀ * A x y) (2/(K:ℝ)^1200+ω))
  refine ⟨R,hR,?_,U,?_,?_⟩
  · exact width_grow w G z γ β R _ _ hw hg hB hz
      ((cut_support_card (Key Z d) _).trans (hwidth.trans hwid)) hsub
  · intro x
    have hC : Contractive (C x) := transfer_short w G z γ β R _ x
    have hh : (V x).card ≤ 4*(U x).card :=
      hcross x (Key (W Z d) d × I) (Key Z d × I)
        (advBlock (base w G z x γ β (C x)) I) (stack (C x) I)
        (adv_block_short (base_short w G z x γ β hγ hβ hC) I) (hC.stack I)
        (fun y => flat (P x y)) (fun y _ => (flat_mass _).trans_le (hp x y))
        (fun y _ => sample_fit w G z x γ β (C x) (P x y) (he x y))
        (block_probe (I := I) w G z γ β R (scale m t) x hw hγ hβ hS)
    have hu : (U x).Nonempty := card_pos.mp (by have := (hv x).card_pos; omega)
    refine ⟨(filter_subset _ _).trans (hs x),hu,?_⟩
    rw [Nat.cast_one,one_mul]
    exact (quarter (ht x) (hv x) hu hh (hc x)).trans hcost
  intro x y hy
  have hy' : opLE (A x y) ((t^m:ℕ):ℝ)⁻¹ ∧
      opLE ((F x y)ᵀ * A x y) (2/(K:ℝ)^1200+ω) := (mem_filter.mp hy).2
  unfold A at hy'
  rw [sample_stack] at hy'
  exact hy'

end LogRank.Drift
