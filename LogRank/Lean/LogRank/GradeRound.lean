module

public import LogRank.GradeRadius

/-! One loss of a coefficient power costs a linear number of splits even when the physical degree has grown. -/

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


variable {g : X → Y → Bool}


def State (g : X → Y → Bool) (z : X → Z → ℝ) (w : Z → ℕ) (T : X → Finset Y)
    (b v j a K B C : ℕ) : Prop :=
  1 ≤ B ∧ RangeOK w B ∧ Width b C w z ∧ (∀ x, (T x).Nonempty) ∧
  (∀ x, en (z x) ≤ allowance b v j) ∧ ∀ x, ∀ y ∈ T x, Fits g z w b a K B x y

omit [Fintype Z] in
theorem RangeOK.mono (hw : RangeOK w B) (hg : B ≤ G) : RangeOK w G :=
  fun i => ⟨(hw i).1,(hw i).2.trans hg⟩

theorem advance_fit [Fintype X] (hk : 1 ≤ k) (hkK : k ≤ K)
    (hv : (2*k+2)^65536 ≤ v) (hb : b = v^k) (hr : (Paths.signed g).rank ≤ b^k)
    (hd : 2*K+2*K+1 ≤ b) (ha : 10 ≤ a) (h : State g z w T b v j a K B C) :
    ∃ (V : Type) (_inst : Fintype V) (u : V → ℕ) (z' : X → V → ℝ) (U : X → Finset Y),
      Counts b (2*k) T U ∧
      State g z' u U b v (j+1) (a-1) (4*K) (8*k*B) (C+stepCost k*(2*k)) := by
  have h₂ : 2 ≤ b := le_trans (by decide) (budget_base hk hv hb)
  obtain ⟨hg,hw,hz,hT,hrow,hrep⟩ := h
  choose f hh hn using fun x => Grade.normalize h₂ x (hrep x)
  have hγ : 1 ≤ 2*(k:ℝ) := by exact_mod_cast (by omega : 1 ≤ 2*k)
  have hs : Pass w (2*B) z T (smallTests f g b a) (2*(k:ℝ)) (1+(2*(k:ℝ))⁻¹)
      b k (2*k) C := by
    refine Grade.passes hk hv hb hr (by omega) hγ rfl _ (hw.mono (by omega)) hz
      (test_rank hh) hT ?_ ?_
    · intro x y
      exact testColumn_mass (hn x y).1.energy ((correction_small g h₂ ha x y).trans (p_small h₂))
    intro x y
    exact quadratic (hn x y).2 (hn x y).1
  obtain ⟨V,inst,u,z',e,U,hU,hu,hW,he,hp⟩ := hs
  have hm : 2*B ≤ 8*k*B := Nat.mul_le_mul_right B (by omega)
  refine ⟨V,inst,u,raised v z',U,hU,by omega,hu.mono hm,
    (hW.smul ((v:ℝ)^16)).smul ((v:ℝ)^16),hU.pos,radius_next hk hv hb hrow he,?_⟩
  intro x y hy
  exact refit hk hkK hv hb hd ha (hn x y).1 e hu hg (hn x y).2
    (watch (a := correction g b a) (f := f) hk hv hb hd hp x y hy) ((hU x).1 hy)

end LogRank.Grade
