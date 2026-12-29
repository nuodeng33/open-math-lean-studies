module

public import LogRank.BlendFactors
public import LogRank.BlendCapacity

/-! Start with the Euclidean price of the sign factorization, regardless of its dimension or the row count. -/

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


variable {g : X → Y → Bool} {A : ℝ}

theorem initial (hk : 1 ≤ k) (hb : 2 ≤ b) (ha : 0 ≤ A) (he : A ≤ (b:ℝ)^k)
    (l : X → Z → ℝ) (w : Y → Z → ℝ) (hw : ∀ y, en (w y) ≤ A^2)
    (hf : ∀ x y, l x ⬝ᵥ w y = Paths.signed g x y) (x : X) (y : Y) :
    Grade.Fits g l (fun _ => 1) b (k+10) k k x y := by
  apply fits_start
  apply Represents.extend (k := 1) hk
  refine ⟨place (letter Z) (w y),place_out _ _ (no_letter Z),?_,?_⟩
  · rw [en_place]
    have h' := he.trans (pow_le_pow_right₀ (b_one hb) (by omega : k ≤ k+10))
    exact (hw y).trans (pow_le_pow_left₀ ha h' _)
  intro i
  rw [read_letters,sub_dotProduct,hf,hf]

variable [Fintype X] [Fintype Y] [Nonempty Y]

theorem initial_state (h : Room p k v b) (hr : (Paths.signed g).rank ≤ b^p)
    (ha : 0 ≤ A) (he : A ≤ (b:ℝ)^k) (hf : Price (Paths.signed g) A) :
    ∃ (d : ℕ) (z : X → Fin d → ℝ),
      State g z (fun _ => 1) (fun _ => univ) b v 0 (k+10) k k (p+1) := by
  obtain ⟨d,l,w,hd,hl,hw,ht⟩ := hf.short
  have hk := h.pos
  have hb : 2 ≤ b := le_trans (by decide) h.support.big
  refine ⟨d,l,hk,fun _ => ⟨le_rfl,hk⟩,width_start _ hb (by rw [Fintype.card_fin,hd];exact hr),
    fun _ => univ_nonempty,?_,fun x y _ => initial hk hb ha he l w hw ht x y⟩
  intro x
  rw [allowance,pow_zero,mul_one]
  exact (hl x).trans (one_le_pow₀ (b_one hb))

end LogRank.Blend
