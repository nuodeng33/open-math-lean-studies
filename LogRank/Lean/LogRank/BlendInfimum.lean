module

public import LogRank.BlendFactors

/-! The normalized real factorization price gamma₂ as an infimum over all finite feature types. -/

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


open Real

def feasible (S : Matrix X Y ℝ) := {A : ℝ | 0 ≤ A ∧ Price S A}

def gamma2 (S : Matrix X Y ℝ) := sInf (feasible S)

variable {S : Matrix X Y ℝ} {A D : ℝ}

theorem Price.mono (h : Price S A) (ha : 0 ≤ A) (hd : A ≤ D) : Price S D := by
  obtain ⟨H,inst,l,u,hl,hu,he⟩ := h
  exact ⟨H,inst,l,u,hl,fun y => (hu y).trans (pow_le_pow_left₀ ha hd 2),he⟩

theorem gamma_nn (S : Matrix X Y ℝ) : 0 ≤ gamma2 S :=
  Real.sInf_nonneg fun _ h => h.1

theorem gamma_le (ha : 0 ≤ A) (h : Price S A) : gamma2 S ≤ A :=
  csInf_le (show BddBelow (feasible S) from ⟨0,fun _ hx => hx.1⟩) ⟨ha,h⟩

variable [Fintype X] [Fintype Y] {g : X → Y → Bool}

theorem initial_price (g : X → Y → Bool) : Price (Paths.signed g) (((commMatrix g).rank:ℝ)+1) := by
  obtain ⟨z,y,hz,hy,he⟩ := Angle.bit_chart g
  let s := ((bitMatrix g).rank:ℝ)+1
  have hs : 0 < s := by unfold s;positivity
  have hp := sqrt_pos.mpr hs
  refine ⟨_,inferInstance,fun i => (√s)⁻¹ • z i,fun j => √s • y j,?_,?_,?_⟩
  · intro i
    rw [Square.en_factor,inv_pow,sq_sqrt hs.le,inv_mul_le_iff₀ hs,mul_one]
    exact hz i
  · intro j
    rw [Square.en_factor,sq_sqrt hs.le,sq]
    exact mul_le_mul_of_nonneg_left (hy j) hs.le
  intro i j
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ hp.ne',he]

theorem price_of_gamma (h : gamma2 (Paths.signed g) < A) :
    Price (Paths.signed g) A := by
  have hn : (feasible (Paths.signed g)).Nonempty := ⟨_,by positivity,initial_price _⟩
  obtain ⟨x,hx,he⟩ := exists_lt_of_csInf_lt hn h
  exact hx.2.mono hx.1 he.le

end LogRank.Blend
