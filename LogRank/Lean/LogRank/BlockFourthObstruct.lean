module

public import LogRank.BlockFourthSurvive

/-! There are few inexpensive rows and a large fourth moment orthogonal to every prescribed short list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockFourth

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BlockTilt BlockQuad BlockComm BlockMoment PairLaw
variable {s t l α β ρ γ : ℝ}


variable [Fintype X] [Fintype Y] [Nonempty Y] {f : X → Y → Bool}
variable [Fintype I] {a : X → I → ℝ} {B : Y → I → ℝ}

theorem Critical.few (hf : Critical f r k) (ha : Chart f a B (height r)) :
    2^(height r)*(univ.filter fun x => Fits f a B x k).card < Fintype.card X := by
  by_contra! he
  exact hf.2 (Pass.available (q := height r) ⟨I,inferInstance,a,B,ha,he⟩)

theorem Critical.tail (hf : Critical f r k) (ha : Chart f a B (height r))
    [Fintype J] (E : J → Matrix I I ℝ) (hk : (Fintype.card J)^2 ≤ k) :
    ∃ M, (∀ j, dot M (E j) = 0) ∧
      k*mass M < mean (fun y => (test M (B y))^2) := by
  by_contra! he
  have hb : Fourth B E k := fun M hm => he M hm
  have hv := hf.few ha
  rw [filter_true_of_mem (fun i _ => hb.fits ha hk i),card_univ] at hv
  exact hv.not_ge (Nat.le_mul_of_pos_left _ (by positivity))

omit [Fintype I] in
theorem Critical.moments (hf : Critical f r k) :
    ∃ (I : Type) (_ : Fintype I) (a : X → I → ℝ) (B : Y → I → ℝ),
    Fintype.card I = (Paths.signed f).rank ∧ Chart f a B (height r) ∧
    2^(height r)*(univ.filter fun x => Fits f a B x k).card < Fintype.card X ∧
    ∀ {J : Type} [Fintype J] (E : J → Matrix I I ℝ), (Fintype.card J)^2 ≤ k →
      ∃ M, (∀ j, dot M (E j) = 0) ∧
        k*mass M < mean (fun y => (test M (B y))^2) := by
  obtain ⟨Z,_,w,D,hd,h⟩ := coordinates f hf.1
  exact ⟨Z,inferInstance,w,D,hd,h,hf.few h,fun E hE => hf.tail h E hE⟩

end LogRank.BlockFourth
