module

public import LogRank.DeltaFitGrade
public import LogRank.Ribbon

/-! Use the two-parameter budget to record one probe and its retained populations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.DeltaFit

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
open MatchScale (cutWidth cutScale)

open Square Grade Rounds
variable {X Y Z I : Type} [Fintype Z] [Fintype I]
    {r b k d q e t P₀ B C D G : ℕ} {γ β : ℝ} {w : Z → ℕ} {z : X → Z → ℝ}
    {P : X → Y → Matrix (Key Z D) I ℝ} {T : X → Finset Y}

theorem select (hc : Budget r b k d q e t P₀)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hz : Width b C w z)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hp : spanBound P (r^2+r)) (hT : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (hz₀ : ∀ x y, E₀ (d := D) w G z x * P x y = 0) :
    ∃ R : X → Square.Op Z D, (∀ x, Angle.mass (R x) ≤ 1) ∧
      Width b (C+stepCost k) (Grade.next w G) (enlarge w G z γ β R (cutScale d t)) ∧
      ∃ U, Ribbon.Counts P₀ 1 T U ∧ Ribbon.Exposed w G z γ β R (cutScale d t) b P U := by
  obtain ⟨R,hR,hzero,U,hU⟩ :=
    DeltaFit.advance w G γ β hw hγ hβ z T P hc.rank hc.valid hp hT hu hz₀
  refine ⟨R,hR,?_,U,fun x => ?_,?_⟩
  · have hs := (cut_support_card (Key Z D) _).trans hc.width
    rw [stepCost,← Nat.add_assoc C (2*k+1028) 6]
    exact width_grow w G z γ β R _ _ hw hg hc.lo hz hs hzero
  · obtain ⟨hs,hne,hcost,_⟩ := hU x
    refine ⟨hs,hne,hcost.trans ?_⟩
    rw [Nat.cast_one,one_mul]
    exact hc.log
  intro x y hy
  rw [hc.power]
  exact (hU x).2.2.2 y hy

end LogRank.DeltaFit
