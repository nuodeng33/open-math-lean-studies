module

public import RankCompetition.TR05.FanEmbed
public import RankCompetition.TR05.FanScale
public import Mathlib.NumberTheory.Bertrand

/-!
Explicit sufficient conditions for long alphabets. The largest
mode need not occur in any of the sets used for code evaluation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Alphabet
variable {q k N : ℕ}

def available (n : Fin d → ℕ) (S : Finset (Fin d)) (q : ℕ) :=
  (univ : Finset S).filter fun i : S => q ≤ n i

theorem supply (p : Full n) (hq : q.Prime) (hk : 2*k+7 ≤ q)
    (hm : 2*k+7 ≤ (available n S q).card)
    (hn : N ≤ q^(k+1)) :
    Supply p S N := by
  let _ : Fact q.Prime := ⟨hq⟩
  let _ : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin (2*k+7)) ≤ Fintype.card (available n S q) by simpa using hm)
  let u : Fin (2*k+7) ↪ S := ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩
  intro W _ o hw
  obtain ⟨w,ha⟩ := rs (I:=W) (K:=ZMod q) (t:=2*k+7) (k:=k)
    (by simpa [ZMod.card] using hk) (by simpa [ZMod.card] using hw.trans hn)
  exact install p o u ha le_rfl (by
    intro j
    rw [ZMod.card]
    exact (mem_filter.mp (e j).property).2)

theorem lower {q q' : ℕ} (h : q' ≤ q) :
    available n S q ⊆ available n S q' := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,h.trans (mem_filter.mp hi).2⟩

theorem via_prime (p : Full n) (hq : 2*k+7 ≤ q)
    (hm : 2*k+7 ≤ (available n S (2*q)).card)
    (hn : N ≤ q^(k+1)) :
    Supply p S N := by
  obtain ⟨q',h,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
  exact supply p h (hq.trans hl.le) (hm.trans (card_le_card (lower hu)))
    (hn.trans (Nat.pow_le_pow_left hl.le _))

open Confluence.Band

theorem comparable {b : ℕ} (p : Full n)
    (hd : 13 ≤ S.card) (hl : 13 ≤ q)
    (hm : ∀ i ∈ S, 2*q ≤ n i)
    (hh : height n S ≤ b*q) (hb : 12*b^3 ≤ q) :
    Supply p S (reserve (height n S)) := by
  have ht : (univ.filter fun i : S => 2*q ≤ n i) = univ :=
    filter_true_of_mem (fun i _ => hm i i.property)
  have he : 2 ≤ height n S := by
    have h₁ : ∑ _i ∈ S, 1 ≤ height n S :=
      sum_le_sum fun i hi => show 1 ≤ n i - 1 by have := hm i hi;omega
    simp only [sum_const,smul_eq_mul,mul_one] at h₁
    omega
  apply via_prime (k:=3) p hl (by rw [available,ht,card_univ,Fintype.card_coe];exact hd)
  calc
    _ ≤ 12 * height n S ^ 3 := reserve_le he
    _ ≤ 12 * (b*q)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh 3)
    _ = (12*b^3)*q^3 := by ring
    _ ≤ q*q^3 := Nat.mul_le_mul_right _ hb
    _ = q^(3+1) := by ring

end Alphabet

end RankCompetition.TR05.Fan
