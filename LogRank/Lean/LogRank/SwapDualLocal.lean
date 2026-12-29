module

public import LogRank.SwapDualSurvive

/-! The certificates use all rows of the current restriction. Only columns have to be selected. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapDual

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real Angle BlockTilt BlockQuad BlockComm SwapBasis
variable {s t l ρ : ℝ}

open BlockMoment
variable [Fintype I] [Fintype J] [Fintype X]
  {a : X → I → ℝ} {g : X → J → ℝ} {x : X}

variable [Fintype Y] {f : X → Y → Bool} {B : Y → I → ℝ}

theorem Critical.few (hf : Critical f r h k)
    (ha : Labels f a B h) (hg : ∀ i, g i ⬝ᵥ g i = 1) (hj : Fintype.card J ≤ 2^h) :
    2^h*(univ.filter fun x => Bound a g x (√k)).card < Fintype.card X := by
  by_contra! he
  simp only [bound_iff] at he
  exact hf.2 (good_iff.mpr ⟨I,inferInstance,J,inferInstance,a,B,g,ha,hg,hj,he⟩)

theorem Critical.signed (hf : Critical f r h k)
    (ha : Labels f a B h) (hg : ∀ i, g i ⬝ᵥ g i = 1) (hj : Fintype.card J ≤ 2^h) :
    ∃ U : Finset X, 2^h * U.card < Fintype.card X ∧
      ∀ x ∉ U, ∃ v : X → I → ℝ, v x = 0 ∧
        √k * nuclear (test a g x v) < response a x v := by
  refine ⟨_,hf.few ha hg hj,fun x hx => ?_⟩
  have hn : ¬ Bound a g x (√k) := fun hh => hx (mem_filter.mpr ⟨mem_univ _,hh⟩)
  unfold Bound at hn
  push Not at hn
  obtain ⟨v,hv⟩ := hn
  refine ⟨v - Pi.single x (v x),by simp,?_⟩
  have h₀ : tensor (v x) (0 : J → ℝ) = 0 := by ext; simp [tensor]
  simpa only [map_sub,test_at,response_at,h₀,vecMulVec_zero,sub_self,dotProduct_zero,
    sub_zero] using hv

def OneSide (f : X → Y → Bool) (h k b : ℕ) :=
  ∀ (A : Finset X) (B : Finset Y), A.Nonempty → B.Nonempty →
    ∃ V ⊆ B, B.card ≤ 2^b*V.card ∧ Good (block f A V) h k h

omit [Fintype I] [Fintype J] in
theorem cost (hh : height r ≤ h) (hr : (commMatrix f).rank ≤ r) (hk : 0 < k)
    (ha : ∀ {I J : Type} [Fintype I] [Fintype J] (l : I ↪ X) (e : J ↪ Y),
       OneSide (fun i j => f (l i) (e j)) h k b) :
    detCommComplexity f ≤ 65000000*h^5*k+(height r+1)*b := by
  by_contra! hn
  obtain ⟨I,J,_,_,l,e,A,B,hA,hB,ht⟩ := persistent hh hr hk hn
  obtain ⟨V,hv,hc,he⟩ := ha l e A B hA hB
  exact (ht A (subset_refl _) V hv (Nat.le_mul_of_pos_left _ (by positivity)) hc).1.2 he

end LogRank.SwapDual
