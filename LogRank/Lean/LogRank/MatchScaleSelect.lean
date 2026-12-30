module

public import LogRank.MatchScaleGrade
public import LogRank.Ribbon

/-! Control the precision, alphabet size and log retention
with independent inequalities. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.MatchScale

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d p t a e r : ℕ}

open Rounds Grade
variable {X Y Z I V : Type} {b k j m q C G P₀ : ℕ} [Fintype Z] [Fintype I] [Fintype V]
    {z : X → Z → ℝ} {z' : X → V → ℝ} {w : Z → ℕ} {u : V → ℕ}
    {γ β S : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {T U : X → Finset Y}

structure Budget (r b k q e t P₀ : ℕ) : Prop where
  lo : 2 ≤ b
  valid : Room q e t
  rank : r^2+r ≤ t^e
  width : cutWidth (r^2+r) q t ≤ b^(2*k+1028)
  power : b^16 = t^q
  log : 1 + (t:ℝ)^(6*q+32) * Real.log ((↑(r^2+r):ℝ)+1) ≤ (P₀:ℝ)^131

theorem select (hc : Budget r b k q e t P₀)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hz : Width b C w z)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hp : spanBound P (r^2+r)) (hT : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (hz₀ : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    ∃ R : X → Square.Op Z d, (∀ x, Angle.mass (R x) ≤ 1) ∧
      Width b (C+stepCost k) (next w G) (enlarge w G z γ β R (cutScale q t)) ∧
      ∃ U, Ribbon.Counts P₀ 1 T U ∧ Ribbon.Exposed w G z γ β R (cutScale q t) b P U := by
  obtain ⟨R,hR,hzero,U,hU⟩ :=
    MatchScale.advance w G γ β hw hγ hβ z T P hc.rank hc.valid hp hT hu hz₀
  refine ⟨R,hR,?_,U,fun x => ?_,?_⟩
  · have hs := (cut_support_card (Key Z d) _).trans hc.width
    rw [stepCost,← Nat.add_assoc C (2*k+1028) 6]
    exact width_grow w G z γ β R _ _ hw hg hc.lo hz hs hzero
  · obtain ⟨hs,hne,hcost,_⟩ := hU x
    refine ⟨hs,hne,hcost.trans ?_⟩
    rw [Nat.cast_one,one_mul]
    exact hc.log
  intro x y hy
  rw [hc.power]
  exact (hU x).2.2.2 y hy

end LogRank.MatchScale
