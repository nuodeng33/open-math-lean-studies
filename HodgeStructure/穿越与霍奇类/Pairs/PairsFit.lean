import PairsLift
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

noncomputable section
namespace RootBudget
variable {K : Type} [Field K] {s : Polynomial K} {n m k r : ℕ}
variable {ι : Type} [Fintype ι]
open Polynomial Finset

def Fit (n : ℕ) (s : K[X]) (m : ℕ) (q : ℕ → K[X]) (e : Bool) : Prop :=
  q 0 ≠ 0 ∧ Cap n m q ∧ ∃ p, Cap n m p ∧
    if e then Jet n s p q else Jet n s q p

theorem rightAtZero {q p : ℕ → K[X]} (hs : IsRootJet n s) (hn : 1 ≤ n)
    (hg : Jet n s q p) : q 0 = p 0 := by
  have he := hg 0 hn
  simpa [coeff_zero_eq_eval_zero,hs.1] using he

theorem fitCost {q : ℕ → K[X]} {e : Bool} (hs : IsRootJet n s) (hn : 1 ≤ n)
    (h : Fit n s m q e) : n ≤ 2*m+1 := by
  obtain ⟨hq,hc,p,hp,hg⟩ := h
  cases e
  · change Jet n s q p at hg
    have hne : p 0 ≠ 0 := by rw [←rightAtZero hs hn hg]; exact hq
    have := movingLower hs hn hne hg hc hp
    omega
  · change Jet n s p q at hg
    have := movingLower hs hn hq hg hp hc
    omega

theorem dualCost {q : ℕ → K[X]} {e f : Bool} (hs : IsRootJet n s) (hn : 2 ≤ n)
    (h : Fit n s m q e) (g : Fit n s m q f) (hneq : e ≠ f) : n ≤ 2*m := by
  have h1 : Fit n s m q true ∧ Fit n s m q false := by
    cases e <;> cases f <;> first | exact ⟨h,g⟩ | exact ⟨g,h⟩ | contradiction
  obtain ⟨⟨hq,hc,p,hp,hg⟩,⟨_,_,u,hu,ht⟩⟩ := h1
  change Jet n s p q at hg
  change Jet n s q u at ht
  have := sharedLower hs hn hq hg ht hp hc hu
  omega

variable [NeZero (2:K)]

theorem fitOne (hs : IsRootJet n s) (hn : 1 ≤ n) (hm : n ≤ 2*m+1) (e : Bool) :
    ∃ q, Fit n s m q e := by
  obtain ⟨p,q,hq,h,hp,hb⟩ := (moves_iff hs hn).mpr hm
  cases e
  · exact ⟨p,by rwa [rightAtZero hs hn h],hp,q,hb,h⟩
  · exact ⟨q,hq,hb,p,hp,h⟩

theorem fitBoth (hs : IsRootJet n s) (hn : 2 ≤ n) (hm : n ≤ 2*m) :
    ∃ q, ∀ e, Fit n s m q e := by
  obtain ⟨p,q,u,hq,h,g,hp,hb,hu⟩ := (shares_iff hs hn).mpr hm
  refine ⟨q,fun e => ?_⟩
  cases e
  · exact ⟨hq,hb,u,hu,g⟩
  · exact ⟨hq,hb,p,hp,h⟩


end RootBudget
