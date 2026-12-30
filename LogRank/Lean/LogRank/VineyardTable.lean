module

public import LogRank.VineyardSelection

/-! One prepared coordinate system for all the actual columns of an arbitrary rank-bounded table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



def budget (k : ℕ) := (k:ℝ)+3

def fee (k n D : ℕ) (θ : ℝ) := (2/allowance (budget k) θ D)^n

structure Model (f : X → Y → Bool) (k n D : ℕ) (θ : ℝ)
    (U : Finset X) (z : ↥U → I → ℝ) (S : Finset ↥U) : Prop where
  pop : U.Nonempty
  retained : (Fintype.card X:ℝ) ≤ fee k n D θ * U.card
  ready : Prepared z D (budget k) θ S
  sign : ∃ b : Y → I → ℝ, (∀ y, en (b y) ≤ 2*budget k) ∧
    ∀ (x : ↥U) y, z x ⬝ᵥ b y = Paths.signed f x y

theorem select [Nonempty X] [Nonempty Y] (f : X → Y → Bool)
    (hr : (commMatrix f).rank ≤ k) (hs : Scale (budget k) θ n) (D : ℕ) :
    ∃ (U : Finset X) (I : Type) (_ : Fintype I) (z : ↥U → I → ℝ) (S : Finset ↥U),
      Model f k n D θ U z S := by
  obtain ⟨I,_,a,b,hi,ha,hb,hv⟩ := RankDesign.chart_tight f hr
  let b' : Y → I → ℝ := fun y => √((k:ℝ)+1) • b y
  have hw (x : X) (y : Y) : a x ⬝ᵥ b' y = Paths.signed f x y := by
    rw [show b' y = √((k:ℝ)+1) • b y from rfl,dotProduct_smul,smul_eq_mul,hv,
      mul_div_cancel₀ _ (by positivity)]
  have hb' (y : Y) : en (b' y) ≤ budget k := by
    rw [show b' y = √((k:ℝ)+1) • b y from rfl,Square.en_factor,Real.sq_sqrt (by positivity),en,hb]
    unfold budget
    linarith
  have h₁ : (Fintype.card I:ℝ)+1 ≤ budget k := by
    have h₀ : (Fintype.card I:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast hi
    unfold budget
    linarith
  have h₂ (x : X) (y : Y) : |a x ⬝ᵥ b' y| ≤ 1 := by
    rw [hw]
    cases hh : f x y <;> simp [Paths.signed,hh]
  obtain ⟨U,z,c,hn,hc,h,he,ht⟩ := hs.compress D a b' h₁ (fun i => (ha i).le) hb' h₂
  obtain ⟨S,hS⟩ := h.choose
  exact ⟨U,I,inferInstance,z,S,hn,hc,hS,c,he,fun i y => (ht _ _).trans (hw i y)⟩

end LogRank.Vineyard
