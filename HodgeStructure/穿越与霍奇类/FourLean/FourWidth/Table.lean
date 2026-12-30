import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.Pi
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Span.Defs
import Mathlib.Tactic.Ring

namespace FourWidth
open Finset

variable {I R : Type*} [Fintype I] [CommRing R]

def Eval (z t : I → R) : R := ∑ i, t i * z i

def On (S : Finset I) (t : I → R) : Prop := ∀ i, i ∉ S → t i = 0

def Short (z : I → R) (w : ℕ) : Set (I → R) :=
  {t | Eval z t = 0 ∧ ∃ S : Finset I, S.card ≤ w ∧ On S t}

def Generated (z : I → R) (w : ℕ) : Submodule R (I → R) :=
  Submodule.span R (Short z w)

theorem eval_sub (z v u : I → R) : Eval z (v - u) = Eval z v - Eval z u := by
  simp only [Eval, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem eval_smul (z v : I → R) (r : R) : Eval z (r • v) = r * Eval z v := by
  simp only [Eval, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

theorem eval_single [DecidableEq I] (z : I → R) (i : I) (r : R) :
    Eval z (Pi.single i r) = r * z i := by
  unfold Eval
  rw [sum_eq_single i]
  · simp
  · intro a _ h
    simp [h]
  simp

variable [LinearOrder I]

theorem four {a b c d : I} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {z : I → R} {x y : R} (he : z b - z c = x * z a + y * z d) :
    ∃ t, Eval z t = 0 ∧ t b = 1 ∧ On {a,b,c,d} t ∧ t ∈ Generated z 4 := by
  let t : I → R := Pi.single b 1 - Pi.single c 1 - Pi.single a x - Pi.single d y
  have hz : Eval z t = 0 := by
    simp only [t, eval_sub, eval_single, one_mul, he]
    ring
  have ht : t b = 1 := by
    simp [t, hab.ne', hbc.ne, (hbc.trans hcd).ne]
  have hs : On {a,b,c,d} t := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    simp [t, hj.1, hj.2.1, hj.2.2.1, hj.2.2.2]
  have hcard : ({a,b,c,d} : Finset I).card ≤ 4 := by
    have h1 := card_insert_le a ({b,c,d} : Finset I)
    have h2 := card_insert_le b ({c,d} : Finset I)
    have h3 := card_insert_le c ({d} : Finset I)
    have h4 := card_singleton d
    omega
  exact ⟨t,hz,ht,hs,Submodule.subset_span (R := R) (s := Short z 4) ⟨hz,_,hcard,hs⟩⟩

def CanDrop (z : I → R) (S : Finset I) : Prop :=
  ∃ b ∈ S, ∃ t, Eval z t = 0 ∧ t b = 1 ∧ On S t ∧ t ∈ Generated z 4

def Represents (z : I → R) (S T : Finset I) : Prop :=
  ∀ t, Eval z t = 0 → On S t → ∃ u, Eval z u = 0 ∧ On T u ∧ t-u ∈ Generated z 4

theorem eliminate {z : I → R} {S : Finset I} (h : CanDrop z S) :
    ∃ b ∈ S, Represents z S (S.erase b) := by
  obtain ⟨b,hb,t,ht,htb,hs,hg⟩ := h
  refine ⟨b,hb,?_⟩
  intro v hv hvs
  refine ⟨v - v b • t, by rw [eval_sub, eval_smul, hv, ht, mul_zero, sub_zero], ?_, ?_⟩
  · intro j hj
    rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hbj : j = b
    · rw [hbj, htb, mul_one, sub_self]
    have hn : j ∉ S := fun hin => hj (mem_erase.mpr ⟨hbj,hin⟩)
    rw [hvs j hn, hs j hn, mul_zero, sub_zero]
  rw [sub_sub_cancel]
  exact (Generated z 4).smul_mem _ hg

theorem thinning {z : I → R} (N : ℕ) (hd : ∀ S : Finset I, N < S.card → CanDrop z S)
    (S : Finset I) : ∃ T ⊆ S, T.card ≤ N ∧ Represents z S T := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : N < S.card
    · obtain ⟨b,hb,hr⟩ := eliminate (hd S h)
      obtain ⟨T,hT,hN,hrep⟩ := ih _ (erase_ssubset hb)
      refine ⟨T, hT.trans (erase_subset _ _), hN, ?_⟩
      intro t ht hts
      obtain ⟨u,hu,hus,hg⟩ := hr t ht hts
      obtain ⟨v,hv,hvs,hg'⟩ := hrep u hu hus
      refine ⟨v,hv,hvs,?_⟩
      rw [← sub_add_sub_cancel t u v]
      exact (Generated z 4).add_mem hg hg'
    refine ⟨S,Subset.rfl,not_lt.mp h,?_⟩
    intro t ht hts
    exact ⟨t,ht,hts,by rw [sub_self]; exact (Generated z 4).zero_mem⟩

end FourWidth
