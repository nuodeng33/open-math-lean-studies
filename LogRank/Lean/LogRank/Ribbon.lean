module

public import LogRank.RibbonSelect

/-! Iterate the improved rank test. Each pass has one common recoding,
the original graded measurement bounds and an individual price in each row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ribbon

open Finset Matrix Real

open Jet Moment Rounds Compression Grade
open scoped Classical
variable {X Y Z I V : Type} {b k j m r d C G e : ℕ} [Fintype Z] [Fintype I] [Fintype V]
    {z : X → Z → ℝ} {z' : X → V → ℝ} {w : Z → ℕ} {u : V → ℕ}
    {γ β S : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {T U : X → Finset Y}

def Pass (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (γ β : ℝ) (b k j C : ℕ) :=
  ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
    (φ : Morph w G z u z' d) (U : X → Finset Y), Counts b j T U ∧
    RangeOK u G ∧ Width b (C+stepCost k*j) u z' ∧
    (∀ x, en (z' x) ≤ (β^2)^j * (en (z x)+(j:ℝ)*(Jet.SharpCross.cutScale (b^16))^2)) ∧
    Clean φ P U γ j b

theorem passes_of_power (hb : 32 ≤ b) (hk : 2*k+2 ≤ b) (he : 2*k+2 ≤ 16*e)
    (ht : 2^(8192*(e+3)) ≤ b^16) (hr : r ≤ b^k)
    (hg : 1 ≤ G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (j : ℕ) (hw : RangeOK w G) (hz : Width b C w z)
    (hp : spanBound P (r^2+r)) (hT : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (hz₀ : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    Pass w G z T P γ β b k j C := by
  induction j generalizing C Z I T with
  | zero =>
    exact ⟨Z,inferInstance,w,z,Morph.ident w G z _,T,Counts.self hT _,hw,
      by simpa using hz,by simp,clean_start hz₀⟩
  | succ j ih =>
    obtain ⟨R,hR,hZ,U,hU,hg'⟩ := select_ready hb hk he ht hr hw hg hz hγ hβ hp hT hu hz₀
    let s := Jet.SharpCross.cutScale (b^16)
    let z₁ := enlarge w G z γ β R s
    let P₁ := remain w G z γ β R s P
    have hm (x y) : Angle.mass (P₁ x y) ≤ 1 := (remain_mass hγ hβ x y).trans (hu x y)
    have hn (x y) : E₀ (d := d) (next w G) G z₁ x * P₁ x y = 0 := remain_zero x y
    obtain ⟨V,inst,u,z',φ,U',hU',hw',hc,hrow,hf⟩ :=
      ih (bounded_next hw hg) hZ (remain_rank hp) hU.pos hm hn
    have htest : Exposed w G z γ β R s b P U' := fun x y hy => hg' x y ((hU' x).1 hy)
    refine ⟨V,inst,u,z',_,U',?_,hw',?_,
      next_energy (beta_ge hγ hβ) hR hrow,clean_next hγ (beta_ge hγ hβ) hz₀ htest hf⟩
    · simpa only [Nat.add_comm 1] using hU.trans hU'
    rw [Nat.mul_succ,Nat.add_comm (stepCost k*j),← Nat.add_assoc]
    exact hc

theorem passes_ready (hb : 32 ≤ b) (hk : 2*k+2 ≤ b) (ht : 2^(8192*(k+4)) ≤ b^16)
    (hr : r ≤ b^k) (hg : 1 ≤ G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (j : ℕ) (hw : RangeOK w G) (hz : Width b C w z)
    (hp : spanBound P (r^2+r)) (hT : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    Pass w G z T P γ β b k j C :=
  passes_of_power (e := k+1) hb hk (by omega) ht hr hg hγ hβ j hw hz hp hT hu he

end LogRank.Ribbon
