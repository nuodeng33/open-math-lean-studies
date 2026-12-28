module

public import LogRank.GradeList

/-! Uniform depth of the tests, with an additive increase in the alphabet exponent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Grade

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a : ℕ}
set_option exponentiation.threshold 70000


def Pass (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (γ β : ℝ) (b k t C : ℕ) :=
  ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
    (e : Morph w G z u z' d) (U : X → Finset Y), Counts b t T U ∧
    RangeOK u G ∧ Width b (C+stepCost k*t) u z' ∧
    (∀ x, en (z' x) ≤ (β^2)^t * (en (z x)+(t:ℝ)*(cutScale (b^16))^2)) ∧
    Clean e P U γ t b

theorem passes (hk : 1 ≤ k) (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) (hr : r ≤ b^k)
    (hg : 1 ≤ G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (t : ℕ) (hw : RangeOK w G) (hz : Width b C w z)
    (hp : spanBound P (r^2+r)) (ht : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    Pass w G z T P γ β b k t C := by
  induction t generalizing C Z I T with
  | zero =>
    exact ⟨Z,inferInstance,w,z,Morph.ident w G z _,T,Counts.self ht _,hw,
      by simpa using hz,by simp,clean_start he⟩
  | succ t ih =>
    obtain ⟨R,hR,hZ,U,hU,hg'⟩ := select hk hv hb hr hw hg hz hγ hβ hp ht hu he
    let z₁ := enlarge w G z γ β R (cutScale (b^16))
    let P₁ := remain w G z γ β R (cutScale (b^16)) P
    have hm (x y) : Angle.mass (P₁ x y) ≤ 1 := (remain_mass hγ hβ x y).trans (hu x y)
    have hn (x y) : E₀ (d := d) (next w G) G z₁ x * P₁ x y = 0 := remain_zero x y
    obtain ⟨V,inst,u,z',e,U',hU',hw',hc,hrow,hf⟩ :=
      ih (bounded_next hw hg) hZ (remain_rank hp) hU.pos hm hn
    have htest : Exposed w G z γ β R b P U' := fun x y hy => hg' x y ((hU' x).1 hy)
    refine ⟨V,inst,u,z',_,U',?_,hw',?_,
      next_energy (beta_ge hγ hβ) hR hrow,clean_next hγ (beta_ge hγ hβ) he htest hf⟩
    · simpa only [Nat.add_comm 1] using hU.trans hU'
    rw [Nat.mul_succ,Nat.add_comm (stepCost k*t),← Nat.add_assoc]
    exact hc

end LogRank.Grade
