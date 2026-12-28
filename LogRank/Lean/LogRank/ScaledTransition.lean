module

public import LogRank.ScaledPrice

/-! The projected part of a split is charged to the probe instead of the full word length. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}

open Square


variable [Fintype L] {D t' : ℝ}

theorem scale_transition (z : X → Z → ℝ) (x : X) (G : Matrix (Key Z d) L ℝ)
    (H : Matrix (Key V d) L ℝ) (Q : Op V d)
    (M : Matrix (Key V d) (Key Z d × I) ℝ)
    (hG : Moment.Contractive G) (hc : Moment.Contractive H)
    (hp : ∀ i, G.col i ∈ positive z x) (s : ℕ) (hD : 1 ≤ D) (hs : (s:ℝ) ≤ D)
    (ho : Moment.opLE (F (d := d) z x * spun (Q * M)) t') :
    Square.measure (damp V d D * H) (bundle G M) s ≤
      2 * (Square.measure (damp V d D * H) (M - Q*M) s + t'^2 * Angle.mass G) := by
  let H' := damp V d D * H
  have hh := (scale_price hD s hs H hc (bundle G (Q*M))).trans
    (bundle_loss z x G (Q*M) hp ho)
  have he := measure_add H' (bundle G (M-Q*M)) (bundle G (Q*M)) s
  rw [← bundle_add,sub_add_cancel] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (measure_bundle G _ H' s hG) hh) (by norm_num))

theorem scale_contract (H : Matrix (Key Z d) L ℝ)
    (hc : Moment.Contractive H) (hD : 1 ≤ D) : Moment.Contractive (damp Z d D * H) := by
  intro v
  rw [Moment.test,← mulVec_mulVec]
  exact (damp_contractive Z d hD _).trans (hc v)

end LogRank.Rounds
