module

public import LogRank.DriftLoss

/-! Keep the actual projected pairing at a single transfer. The column index need not be the word space. -/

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

theorem response (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (γ β : ℝ)
    (R : X → Square.Op Z d) (S : ℝ) (x : X) (P : Matrix (Key Z d) I ℝ)
    (H : Matrix (Key (W Z d) d) L ℝ) (hγ : 1 ≤ γ) (hD : γ ≤ D)
    (s : ℕ) (hs : (s:ℝ) ≤ D) (hc : Moment.Contractive H)
    (hp : ∀ i, (damp (W Z d) d D * H).col i ∈ pos (next w G) G (enlarge w G z γ β R S) x) :
    let H' := damp (W Z d) d D * H
    let M := J Z d * divide γ β P
    Square.measure (damp Z d β * ((J Z d)ᵀ * H')) P (s+1) ≤
      2 * (Square.measure H' (M - E₀ (d := d) (next w G) G (enlarge w G z γ β R S) x * M) s +
        Angle.mass ((damp Z d (D/γ) * ((J Z d)ᵀ * H))ᵀ *
          (F₀ (d := d) w G (γ • β • z) x *
            spun (transfer w G z γ β R S x * divide γ β P)))) := by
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
  have hpos (i : L) : L₀.col i ∈ pos w G (γ • β • z) x := by
    apply raise_pos x hg.ne'
    change (damp Z d γ * L₀).col i ∈ _
    unfold L₀ H₀
    rw [← lift_split Z d hg]
    exact addLetters_pos w G (β • z) _ S x (hp i)
  intro H' M
  rw [scale_measure,measure_advance,lift_split Z d hg,bundle_divide]
  let A := E₀ (d := d) (next w G) G (enlarge w G z γ β R S) x
  have hh := scale_price (hγ.trans hD) s hs H hc (bundle L₀ (A*M))
  rw [projected L₀ (A*M) hpos] at hh
  have he := measure_add H' (bundle L₀ (M-A*M)) (bundle L₀ (A*M)) s
  rw [← bundle_add,sub_add_cancel] at he
  unfold Grade.transfer
  rw [Matrix.mul_assoc _ (J Z d)]
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (measure_bundle L₀ _ H' s hl) hh) (by norm_num))

end LogRank.Drift
