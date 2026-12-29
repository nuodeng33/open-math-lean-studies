module

public import LogRank.RootTableProtocol

/-! A two-sided necessary obstruction at every large communication depth. Its uniform exclusion would prove the original conjecture. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootTable

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open PairLaw RootSelect Real
variable {t c s ε δ l : ℝ}

variable [Fintype X] [Fintype Y] [Fintype I]
  {z : Matrix Y I ℝ} {S T : Finset Y} {f : X → Y → Bool} {u : ℕ}

def Stuck (f : X → Y → Bool) (p : ℕ) : Prop :=
  Resistant f p p p (16*p^2) ∧ Resistant (Function.swap f) p p p (16*p^2)

theorem fees (hh : height r ≤ k) :
    8 ≤ 16*k^2 ∧ height r ≤ 16*k^2 ∧ 0 < k ∧ k^2+1 ≤ 16*k^2 ∧
      fee k r ≤ 16*k^2 ∧ rounds r*k ≤ 16*k^2 := by
  have hk := (height_pos r).trans_le hh
  have hk' := Nat.mul_le_mul_left k hh
  unfold fee rounds
  refine ⟨?_,?_,hk,?_,?_,?_⟩ <;> nlinarith

omit [Fintype I] in
theorem both (hr : (commMatrix f).rank ≤ r) (hh : height r ≤ k)
    (hn : 8192*(16*k^2)^4 < detCommComplexity f) :
    ∃ (L J : Type) (_ : Fintype L) (_ : Fintype J) (_ : Nonempty L) (_ : Nonempty J)
      (l : L ↪ X) (e : J ↪ Y), Stuck (fun i j => f (l i) (e j)) k := by
  obtain ⟨hu,hh',hk,hk',hv,hb⟩ := fees hh
  exact obstruction hr hu hh' hk hk hk' hv hb hn

def Escape : Prop :=
  ∃ A p : ℕ, 0 < A ∧ 0 < p ∧
    ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → Bool), (commMatrix f).rank ≤ r → ¬ Stuck f (A*height r^p)

theorem sufficient (h : Escape) : LogRank.Claim := by
  obtain ⟨A,p,hA,hp,he⟩ := h
  apply claim_iff_polyCost.mpr
  refine ⟨8192*(16*A^2)^4,p*8,fun X Y _ _ f => ?_⟩
  let r := (commMatrix f).rank
  have hh : height r ≤ A*height r^p := by
    apply le_trans _ (Nat.le_mul_of_pos_left _ hA)
    simpa only [pow_one] using Nat.pow_le_pow_right (height_pos r) hp
  have ht : detCommComplexity f ≤ 8192*(16*(A*height r^p)^2)^4 := by
    by_contra! hn
    obtain ⟨L,J,_,_,_,_,l,e,hg⟩ := both (f := f) le_rfl hh hn
    exact he r L J _ (rank_pullInputs f l e) hg
  apply (computes_iff _).mpr
  refine ht.trans_eq ?_
  change _ = _ * height r ^ (p*8)
  rw [pow_mul]
  ring

end LogRank.RootTable
