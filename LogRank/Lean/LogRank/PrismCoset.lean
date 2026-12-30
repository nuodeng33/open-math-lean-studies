module

public import LogRank.ForkRanked
public import LogRank.Protocol
public import LogRank.Growth

/-! A shift of the linear image captures the full XOR cost up to the two coset messages. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Prism

open Finset LogRankConjecture LogRank.Fork
open scoped Classical

variable {n : ℕ}

private theorem coset_card (A : Cube n →ₗ[ZMod 2] Cube n) :
    Fintype.card (Cube n ⧸ LinearMap.range A) = Fintype.card (LinearMap.ker A) := by
  have hk := Submodule.card_eq_card_quotient_mul_card (LinearMap.ker A)
  have hr := Submodule.card_eq_card_quotient_mul_card (LinearMap.range A)
  rw [Nat.card_congr A.quotKerEquivRange.toEquiv,mul_comm] at hk
  simp only [Nat.card_eq_fintype_card] at hk hr
  exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos (hr.symm.trans hk)

/-- Each party sends the coset of its input and then uses a local
preimage of the difference from its representative. -/
theorem worst_shift (f : Cube n → Bool) (A : Cube n →ₗ[ZMod 2] Cube n) :
    ∃ s : Cube n, detCommComplexity (fun x y => f (x+y)) ≤
      detCommComplexity (fun x y => f (s+A (x+y))) + 2 * height (Fintype.card (LinearMap.ker A)) := by
  let C := Cube n ⧸ LinearMap.range A
  let q : Cube n → C := (LinearMap.range A).mkQ
  have hq : Function.Surjective q := Submodule.mkQ_surjective _
  choose rep hr using hq
  have diff (x : Cube n) : ∃ y, A y = x - rep (q x) := by
    change x - rep (q x) ∈ LinearMap.range A
    rw [← Submodule.ker_mkQ (LinearMap.range A),LinearMap.mem_ker,map_sub]
    exact sub_eq_zero.mpr (hr (q x)).symm
  choose lift hl using diff
  let tab (s x y : Cube n) := f (s+A (x+y))
  obtain ⟨s,_,hs⟩ := exists_max_image (univ : Finset (Cube n))
    (fun s => detCommComplexity (tab s)) univ_nonempty
  have branch (i j : C) :
      Computes (fun x y => tab (rep i + rep j) (lift x) (lift y))
        (detCommComplexity (tab s)) :=
    ((computes_iff _).mpr (hs (rep i + rep j) (mem_univ _))).pullInputs lift lift
  unfold Computes at branch
  choose P he hd using branch
  have hc : Fintype.card C ≤ 2 ^ height (Fintype.card (LinearMap.ker A)) :=
    (coset_card A).trans_le (lt_two_height _).le
  choose R hR heR using fun i => sendRight hc q (P i) (hd i)
  obtain ⟨L,hL,heL⟩ := sendLeft hc q R hR
  refine ⟨s,Computes.cost_le ⟨L,?_,hL.trans ?_⟩⟩
  · funext x y
    rw [heL,heR,he]
    simp only [tab,map_add,hl]
    exact congrArg f (by abel)
  change _ ≤ detCommComplexity (tab s) + _
  omega

end LogRank.Prism
