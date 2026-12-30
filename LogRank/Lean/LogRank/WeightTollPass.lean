module

public import LogRank.WeightTollEnergy
public import LogRank.MatchScalePass

/-! Carry the weighted energy through all column selections in a pass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.WeightToll

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression Square Grade Rounds
variable {X Z : Type} {j d D k G B n m a : ℕ} {w : Z → ℕ} {c ε S γ β : ℝ}
    {z : X → Z → ℝ}

open MatchScale
variable {Y I V : Type} {b q C P₀ e t r : ℕ} [Fintype Z] [Fintype I] [Fintype V]
    {z' : X → V → ℝ} {u : V → ℕ}
    {P : X → Y → Matrix (Key Z d) I ℝ}
    {R : X → Square.Op Z d} {T U : X → Finset Y}

theorem next_bound (hb : 2 ≤ B) (hG : 1 ≤ G)
    (hβ : 1 ≤ β) (hR : ∀ x, Angle.mass (R x) ≤ 1)
    (h : ∀ x, en (bill B G u (z' x)) ≤ (β^2)^j *
      (en (bill B G (Grade.next w G) (enlarge w G z γ β R S x)) + (j:ℝ)*((B:ℝ)*S)^2))
    (x : X) : en (bill B G u (z' x)) ≤ (β^2)^(j+1) *
      (en (bill B G w (z x)) + (↑(j+1):ℝ)*((B:ℝ)*S)^2) := by
  have h₁ := WeightToll.advance (z := z) (w := w) (S := S) (β := β) (γ := γ) hb hG (hR x)
  apply (h x).trans
  rw [pow_succ _ j,Nat.cast_succ,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add (β^2),add_mul,one_mul]
  have h₂ : 1 ≤ β^2 := one_le_pow₀ hβ
  apply le_trans (add_le_add_left h₁ _)
  rw [add_assoc,add_comm (((B:ℝ)*S)^2)]
  exact add_le_add le_rfl (le_mul_of_one_le_left (by positivity) h₂)

def Pass (w : Z → ℕ) (G : ℕ) (z : X → Z → ℝ) (T : X → Finset Y)
    (P : X → Y → Matrix (Key Z d) I ℝ) (γ β : ℝ) (b k j C q t P₀ B : ℕ) :=
  ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ)
    (φ : Morph w G z u z' d) (U : X → Finset Y), Ribbon.Counts P₀ j T U ∧
    RangeOK u G ∧ Width b (C+stepCost k*j) u z' ∧
    (∀ x, en (bill B G u (z' x)) ≤ (β^2)^j * (en (bill B G w (z x))+(j:ℝ)*((B:ℝ)*cutScale q t)^2)) ∧
    Clean φ P U γ j b

theorem passes (hb : 2 ≤ B) (hc : Budget r b k q e t P₀)
    (hg : 1 ≤ G) (hγ : 1 ≤ γ) (hβ : β = 1+γ⁻¹)
    (j : ℕ) (hw : RangeOK w G) (hz : Width b C w z)
    (hp : spanBound P (r^2+r)) (hT : ∀ x, (T x).Nonempty)
    (hu : ∀ x y, Angle.mass (P x y) ≤ 1) (hz₀ : ∀ x y, E₀ (d := d) w G z x * P x y = 0) :
    Pass w G z T P γ β b k j C q t P₀ B := by
  induction j generalizing C Z I T with
  | zero =>
    exact ⟨Z,inferInstance,w,z,Morph.ident w G z _,T,Ribbon.Counts.self hT _,hw,
      by simpa using hz,by simp,clean_start hz₀⟩
  | succ j ih =>
    obtain ⟨R,hR,hZ,U,hU,hg'⟩ := MatchScale.select hc hw hg hz hγ hβ hp hT hu hz₀
    let s := cutScale q t
    let z₁ := enlarge w G z γ β R s
    let P₁ := remain w G z γ β R s P
    have hm (x y) : Angle.mass (P₁ x y) ≤ 1 := (remain_mass hγ hβ x y).trans (hu x y)
    have hn (x y) : E₀ (d := d) (Grade.next w G) G z₁ x * P₁ x y = 0 := remain_zero x y
    obtain ⟨V,inst,u,z',φ,U',hU',hw',hc,hrow,hf⟩ :=
      ih (bounded_next hw hg) hZ (remain_rank hp) hU.pos hm hn
    have htest : Ribbon.Exposed w G z γ β R s b P U' := fun x y hy => hg' x y ((hU' x).1 hy)
    refine ⟨V,inst,u,z',_,U',?_,hw',?_,
      next_bound hb hg (beta_ge hγ hβ) hR hrow,Ribbon.clean_next hγ (beta_ge hγ hβ) hz₀ htest hf⟩
    · simpa only [Nat.add_comm 1] using hU.trans hU'
    rw [Nat.mul_succ,Nat.add_comm (stepCost k*j),← Nat.add_assoc]
    exact hc

end LogRank.WeightToll
