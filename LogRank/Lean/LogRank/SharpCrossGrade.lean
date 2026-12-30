module

public import LogRank.SharpCross
public import LogRank.GradeProbe

/-! The graded expansion with a common probe support, logarithmic
retention charge n^8 and probe amplitude 2 n^3. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade.SharpCross

open Finset Matrix Jet Moment Real
open scoped Classical
variable {X Y Z I : Type} {d r n e : ℕ}
variable [Fintype Z] [Fintype I] (w : Z → ℕ) (G : ℕ) (γ β : ℝ)

theorem advance (hw : RangeOK w G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ)
    (hrank : r ≤ n^e) (hn : 2^(8192*(e+3)) ≤ n)
    (hr : ∀ x, listRank (fun y => flat (P x y)) ≤ r)
    (hT : ∀ x, (T x).Nonempty) (hp : ∀ x y, Angle.mass (P x y) ≤ 1)
    (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    ∃ R : X → Matrix (Key Z d) (Key Z d) ℝ, (∀ x, Angle.mass (R x) ≤ 1) ∧
      (∀ x i j, j ∉ cutSupport (Key Z d) (Jet.SharpCross.cutWidth r n) → R x i j = 0) ∧
      ∃ U : X → Finset Y, ∀ x, U x ⊆ T x ∧ (U x).Nonempty ∧
      log (((T x).card:ℝ) / (U x).card) ≤ 1 + (n:ℝ)^8 * log ((r:ℝ)+1) ∧
      ∀ y ∈ U x, opLE (F₀ (d := d) w G (γ • β • z) x *
        spun (transfer w G z γ β R (Jet.SharpCross.cutScale n) x *
          divide γ β (P x y))) (n:ℝ)⁻¹ := by
  have hstart (x : X) :=
    Jet.SharpCross.crossed_contraction_supported (fun y => sample w G z x γ β (P x y))
      hrank hn (hT x) (fun y => (sample_mass w G z x γ β hγ hβ _).trans (hp x y))
      ((sample_rank w G z x γ β (P x)).trans (hr x))
  choose V hs R hv hR hsub hc hcross using hstart
  let C := transfer w G z γ β R (Jet.SharpCross.cutScale n)
  let U := fun x => small (V x) (fun y => sample w G z x γ β (P x y)) (stack (C x) I) (n:ℝ)⁻¹
  refine ⟨R,hR,hsub,U,?_⟩
  intro x
  have hC : Contractive (C x) := transfer_short w G z γ β R _ x
  have hh : (V x).card ≤ 2*(U x).card :=
    hcross x (Key (W Z d) d × I) (Key Z d × I)
      (advBlock (base w G z x γ β (C x)) I) (stack (C x) I)
      (adv_block_short (base_short w G z x γ β hγ hβ hC) I) (hC.stack I)
      (fun y => flat (P x y)) (fun y _ => (flat_mass _).trans_le (hp x y))
      (fun y _ => sample_fit w G z x γ β (C x) (P x y) (he x y))
      (block_probe w G z γ β R _ x hw hγ hβ
        (Jet.SharpCross.cut_scale_pos (Jet.SharpCross.positive hn)))
  have hu : (U x).Nonempty := card_pos.mp (by have := (hv x).card_pos; omega)
  have hus : U x ⊆ V x := fun _ hy => (mem_filter.mp hy).1
  refine ⟨hus.trans (hs x),hu,adv_log_half (hT x) (hv x) hu hh (hc x),?_⟩
  intro y hy
  have hh' : opLE (sample w G z x γ β (P x y) * (stack (C x) I)ᵀ) (n:ℝ)⁻¹ :=
    (mem_filter.mp hy).2
  rw [sample_stack] at hh'
  exact hh'

end LogRank.Grade.SharpCross
