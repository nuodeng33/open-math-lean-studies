module

public import LogRank.BlendSupport

/-! Prepare all contraction tests with a rank exponent independent of their number. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Blend

open Finset Matrix Jet Moment
open scoped Classical
variable {X Y Z I L V : Type} {d k G B t b r n : ℕ}

open Rounds Compression Grade LogRankConjecture
variable {V' : Type} [Fintype Z] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {w : Z → ℕ} {u : V → ℕ} {u' : V' → ℕ}
variable [Fintype I] {γ β : ℝ} {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {U T : X → Finset Y}

variable {v C j K m a p : ℕ}
set_option exponentiation.threshold 70000


theorem select_rank (hm : Support b k) (hr : r ≤ b^k)
    (hw : RangeOK w G) (hg : 1 ≤ G) (hz : Width b C w z)
    (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹) (hp : spanBound P (r^2+r)) (ht : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (he : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    ∃ R : X → Square.Op Z d, (∀ x, Angle.mass (R x) ≤ 1) ∧
      Width b (C+stepCost k) (next w G) (enlarge w G z γ β R (cutScale (b^16))) ∧
      ∃ U, Counts b 1 T U ∧ Exposed w G z γ β R b P U := by
  obtain ⟨R,hR,hzero,U,hU⟩ :=
    advance w G γ β hw hγ hβ z T P (hm.rank hr) hp ht hu he
  refine ⟨R,hR,?_,U,fun x => ?_,fun x y hy => (hU x).2.2.2 y hy⟩
  · have h₂ : 2 ≤ b := le_trans (by decide) (hm.big)
    have hs := (cut_support_card (Key Z d) _).trans (hm.width hr)
    rw [stepCost,← Nat.add_assoc C (2*k+1028) 6]
    exact width_grow w G z γ β R _ _ hw hg h₂ hz hs hzero
  obtain ⟨hs,hne,hcost,_⟩ := hU x
  refine ⟨hs,hne,hcost.trans ?_⟩
  rw [Nat.cast_one,one_mul]
  exact hm.charge hr

theorem passes_rank (hm : Support b k) (hr : r ≤ b^k)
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
    obtain ⟨R,hR,hZ,U,hU,hg'⟩ := select_rank hm hr hw hg hz hγ hβ hp ht hu he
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

end LogRank.Blend
