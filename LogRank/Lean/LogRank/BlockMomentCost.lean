module

public import LogRank.BlockMomentResidual

/-! A communication theorem using only a signed third moment, a projection and an observed rank on each restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockMoment

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm PairLaw
variable {s t l α β ρ γ : ℝ}

variable [Fintype I] [Fintype Y]
  {f : X → Y → Bool} {a : X → I → ℝ} {B : Y → I → ℝ} {x : X}

def Fits [Fintype X] (f : X → Y → Bool) (a : X → I → ℝ) (B : Y → I → ℝ) (x : X) (k : ℕ) :=
  ∃ H, Project H ∧ Low f B x H k ∧ (residual f a B x H).rank ≤ k

theorem Chart.solve [Fintype X] (hc : Chart f a B h) (hx : Fits f a B x k) :
    Solves a x k := by
  obtain ⟨H,hh,hl,hd⟩ := hx
  obtain ⟨R,hr,hf,hz⟩ := projection (residual f a B x H)
  exact ⟨R,side f B x H R,hc.expands hh hz,hl.cost hh hr (hf.trans (Nat.cast_le.mpr hd))⟩

variable [Fintype X]

def Pass (f : X → Y → Bool) (h k q : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (B : Y → I → ℝ),
    Chart f a B h ∧ Fintype.card X ≤ 2^q * (univ.filter fun x => Fits f a B x k).card

omit [Fintype I] in
theorem Pass.available [Nonempty Y] (h₀ : Pass f h k q) : Available f h k q := by
  obtain ⟨Z,_,w,D,H,hc⟩ := h₀
  refine ⟨Z,inferInstance,w,D,H.toLabels,hc.trans (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,H.solve (mem_filter.mp hi).2⟩

omit [Fintype I] in
theorem protocol (hr : (commMatrix f).rank ≤ r) (hk : 0 < k)
    (ha : ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
      (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
      Pass g h k q ∨ Pass (Function.swap g) h k q) :
    detCommComplexity f ≤ BlockComm.bound r h k q :=
  BlockComm.protocol hr hk fun l e => (ha l e).imp Pass.available Pass.available

end LogRank.BlockMoment
