module

public import LogRank.FacetFlowReserve
public import LogRank.FacetFlowTravel

/-! A finite supply of Frobenius energy forbids perpetual removal. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FacetFlow

open Finset Real
open scoped Classical
open Matrix Moment Compression
variable {I J H L Z Y : Type} [Fintype I] [Fintype J] [Fintype H] [Fintype L] [Fintype Z]
    {U V T : Finset Y} {k s a m : ℝ}


variable {v : Y → I → ℝ} {z : Y → Z → ℝ} {Q : Matrix Z I ℝ} {b : ℝ}

def removable (v : Y → I → ℝ) (U : Finset Y) (Q : Matrix Z I ℝ) (b R D : ℝ) : Prop :=
  ∃ V ⊆ U, V.Nonempty ∧ log ((U.card:ℝ) / V.card) ≤ D ∧
    ∃ (J : Type) (_ : Fintype J) (P : Matrix I J ℝ) (u : ℝ),
      R ≤ u ∧ Contractive P ∧ b * u ≤ Angle.mass (Q * P) ∧
      ∀ i ∈ V, test Pᵀ (v i) ≤ 100 * u^2

structure invariant (a b s : ℝ) (v : Y → I → ℝ) (z : Y → Z → ℝ)
    (U : Finset Y) (Q : Matrix Z I ℝ) : Prop where
  short : Contractive Q
  cap : Angle.mass Q / b ≤ 1 / (100 * a)
  saves : ∀ i ∈ U, guarded a b s Q (z i) (v i)

theorem no_removal {D : ℝ} {n : ℕ} (hn : 0 < n)
    (hu : U.Nonempty) (ha : 1 ≤ a) (hb : 0 < b) (hd : 0 ≤ D)
    (h : invariant a b s v z U Q)
    (step : ∀ V ⊆ U, V.Nonempty → log ((U.card:ℝ) / V.card) ≤ (n:ℝ) * D →
      ∀ F : Matrix Z I ℝ, Contractive F → (∀ i ∈ V, s/2 ≤ z i ⬝ᵥ F *ᵥ v i) →
      removable v V F b (1 / (n:ℝ)) D) : False := by
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  refine fall (n := n) (R := 1 / (n:ℝ)) (invariant a b s v z)
    (fun F _ => Angle.mass F / b) hu hd h ?_ ?_ ?_
  · intro i hi
    rw [one_div,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0)]
    exact h.cap.trans_lt ((div_lt_one (by positivity)).mpr (by linarith))
  · exact fun _ _ _ _ _ => div_nonneg (Angle.mass_nn _) hb.le
  intro V hv hne hl F hf
  obtain ⟨W,hw,hw',hwc,J,inst,P,u,hur,hp,hg,he⟩ :=
    step V hv hne hl F hf.short (fun i hi => (hf.saves i hi).keep ha' hb)
  have hu' : 0 ≤ u := le_trans (by positivity) hur
  have hh := (pay ha' hu' hb hp hf.cap hg).1
  refine ⟨W,hw,hw',hwc,F * drain P,⟨drain_apply hp hf.short,?_,?_⟩,?_⟩
  · exact (le_add_of_nonneg_right hu').trans (hh.trans hf.cap)
  · exact fun i hi => (hf.saves i (hw hi)).step ha' hu' hb hp hf.cap hg (he i hi)
  · exact fun _ _ => (add_le_add le_rfl hur).trans hh

end LogRank.FacetFlow
