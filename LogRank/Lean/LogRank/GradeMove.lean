module

public import LogRank.GradeBundle
public import LogRank.GradeTransition

/-! Restrict any later measurement to the exposed leg, without repeated charges for the left dilation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

variable [Fintype Z] (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ β : ℝ)
    (R : X → Matrix (Key Z d) (Key Z d) ℝ) (S : ℝ) (x : X)

open Square Rounds
variable [Fintype L] [Fintype I] {D t' : ℝ}

theorem transfer_measure (P : Matrix (Key Z d) I ℝ)
    (H : Matrix (Key (W Z d) d) L ℝ) (hγ : 1 ≤ γ) (hD : γ ≤ D)
    (s : ℕ) (hs : (s:ℝ) ≤ D) (hc : Moment.Contractive H)
    (hp : ∀ i, (damp (W Z d) d D * H).col i ∈ pos (next w G) G (enlarge w G z γ β R S) x)
    (ho : opLE (F₀ (d := d) w G (γ • β • z) x *
      spun (transfer w G z γ β R S x * divide γ β P)) t') :
    let H' := damp (W Z d) d D * H
    let M := J Z d * divide γ β P
    Square.measure (damp Z d β * ((J Z d)ᵀ * H')) P (s+1) ≤
      2 * (Square.measure H' (M - E₀ (d := d) (next w G) G (enlarge w G z γ β R S) x * M) s +
        t'^2 * Angle.mass H) := by
  let H₀ := (J Z d)ᵀ * H
  let L₀ := damp Z d (D/γ) * H₀
  have hg := zero_lt_one.trans_le hγ
  have hq : 1 ≤ D/γ := (one_le_div hg).mpr hD
  have hl : Contractive L₀ := by
    apply scale_contract _ _ hq
    intro v
    unfold H₀
    rw [Moment.test,← mulVec_mulVec]
    exact ((J_contractive Z d).trans _).trans (hc v)
  have hm : Angle.mass L₀ ≤ Angle.mass H :=
    (adv_mass_left (damp_contractive Z d hq) H₀).trans
      (adv_mass_left (J_contractive Z d).trans H)
  have hpos (i : L) : L₀.col i ∈ pos w G (γ • β • z) x := by
    apply raise_pos x hg.ne'
    change (damp Z d γ * L₀).col i ∈ _
    unfold L₀ H₀
    rw [← lift_split Z d hg]
    exact addLetters_pos w G (β • z) _ S x (hp i)
  dsimp only
  rw [scale_measure,measure_advance,lift_split Z d hg,bundle_divide]
  rw [transfer,Matrix.mul_assoc] at ho
  apply (transition w G (γ • β • z) x L₀ H _ _ hl hc hpos s (hγ.trans hD) hs ho).trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm (sq_nonneg t'))) (by norm_num)

end LogRank.Grade
