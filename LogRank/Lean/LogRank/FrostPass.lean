module

public import LogRank.FrostSelect
public import LogRank.WeightTollPass

/-! Carry the weighted energy through all column selections in a pass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frost

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Grade Rounds
variable {X Z : Type} {j d D k G B n m a : ℕ} {w : Z → ℕ} {c ε S γ β : ℝ}
    {z : X → Z → ℝ}

open MatchScale (cutScale)
variable {Y I V : Type} {b q C P₀ e t r : ℕ} [Fintype Z] [Fintype I] [Fintype V]
    {z' : X → V → ℝ} {u : V → ℕ}
    {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {T U : X → Finset Y}

theorem passes (hb : 2 ≤ B) (hc : Budget r b k q e t P₀)
    (hg : 1 ≤ G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (j : ℕ) (hw : RangeOK w G) (hz : Width b C w z)
    (hp : spanBound P (r^2+r)) (hT : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (hz₀ : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    WeightToll.Pass w G z T P γ β b k j C q t P₀ B := by
  induction j generalizing C Z I T with
  | zero =>
    exact ⟨Z,inferInstance,w,z,Morph.ident w G z _,T,Ribbon.Counts.self hT _,hw,
      by simpa using hz,by simp,clean_start hz₀⟩
  | succ j ih =>
    obtain ⟨R,hR,hZ,U,hU,hg'⟩ := Frost.select hc hw hg hz hγ hβ hp hT hu hz₀
    let s := cutScale q t
    let z₁ := enlarge w G z γ β R s
    let P₁ := remain w G z γ β R s P
    have hm (x y) : Angle.mass (P₁ x y) ≤ 1 := (remain_mass hγ hβ x y).trans (hu x y)
    have hn (x y) : E₀ (d := d) (Grade.next w G) G z₁ x * P₁ x y = 0 := remain_zero x y
    obtain ⟨V,inst,u,z',φ,U',hU',hw',hc,hrow,hf⟩ :=
      ih (bounded_next hw hg) hZ (remain_rank hp) hU.pos hm hn
    have htest : Ribbon.Exposed w G z γ β R s b P U' := fun x y hy => hg' x y ((hU' x).1 hy)
    refine ⟨V,inst,u,z',_,U',?_,hw',?_,
      WeightToll.next_bound hb hg (beta_ge hγ hβ) hR hrow,Ribbon.clean_next hγ (beta_ge hγ hβ) hz₀ htest hf⟩
    · simpa only [Nat.add_comm 1] using hU.trans hU'
    rw [Nat.mul_succ,Nat.add_comm (stepCost k*j),← Nat.add_assoc]
    exact hc

end LogRank.Frost
