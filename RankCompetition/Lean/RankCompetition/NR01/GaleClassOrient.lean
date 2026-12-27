module

public import RankCompetition.NR01.GaleClassEncoding
public import RankCompetition.NR01.GaleClassCuts

/-!
# Dihedral relabeling and sign changes at the seam
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale

namespace Classify

open Bits

variable {m d : ℕ} {s : Label → Bool}

def placeLabel (d : ℕ) (i : Label) : Label :=
  ⟨send d i.val,by unfold send;split <;> exact Nat.mod_lt _ (by decide)⟩

theorem place_inj (d : ℕ) : Function.Injective (placeLabel d) := by
  intro a b he
  have h : send d a.val = send d b.val := congrArg Fin.val he
  apply Fin.ext
  by_cases h' : d < 9 <;> simp only [send,h',↓reduceIte] at h <;> omega

def perm (d : ℕ) : Equiv.Perm Label :=
  Equiv.ofBijective (placeLabel d) (Finite.injective_iff_bijective.mp (place_inj d))

theorem sent (d : ℕ) (i : Label) : (perm d i).val = send d i.val := rfl

theorem order_test (hd : d < 18) {i j : Label} (h : i ≠ j) :
    decide (perm d i < perm d j) = Bool.xor (Bool.xor (decide (i < j))
      (Bool.xor (wrap d i.val) (wrap d j.val))) (decide (9 ≤ d)) := by
  have ht : allBelow (fun u => allBelow (fun a => allBelow (fun b =>
      (a == b) || (decide (send u a < send u b) == Bool.xor (Bool.xor (decide (a < b))
        (Bool.xor (wrap u a) (wrap u b))) (decide (9 ≤ u)))) 9) 9) 18 = true := by
    decide +kernel
  have h₁ := allBelow_sound ht hd
  have h₂ := allBelow_sound h₁ i.isLt
  have h₃ := allBelow_sound h₂ j.isLt
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at h₃
  exact h₃.resolve_left (fun e => h (Fin.ext e))

theorem cancel_parity (m₁ m₂ c₁ c₂ w₁ w₂ r l : Bool)
    (h : Bool.xor (Bool.xor m₁ c₁) w₁ = Bool.xor (Bool.xor m₂ c₂) w₂) :
    Bool.xor (Bool.xor (Bool.xor l (Bool.xor w₁ w₂)) r) (Bool.xor m₁ m₂) =
      Bool.xor (Bool.xor l (Bool.xor c₁ c₂)) r := by
  revert h l r w₂ w₁ c₂ c₁ m₂ m₁
  decide +kernel

theorem relation (hs : SameColors s m) (hd : d < 18) {z : Roster}
    (ha : aligned m z.sign d = true) (i j : Label) (hne : i ≠ j) :
    arrow s (perm d i) (perm d j) = Bool.xor (arrow z.color i j) (decide (9 ≤ d)) := by
  have hp := allBelow_sound ha i.isLt
  have hq := allBelow_sound ha j.isLt
  have he : parity m z.sign d i = parity m z.sign d j :=
    (beq_iff_eq.mp hp).trans (beq_iff_eq.mp hq).symm
  have he' : Bool.xor (s (perm d i)) (s (perm d j)) =
      Bool.xor (m.testBit (send d i)) (m.testBit (send d j)) := by
    rw [Bool.eq_iff_iff,xor_true,xor_true]
    exact not_congr (hs (perm d i) (perm d j))
  rw [arrow,arrow,order_test hd hne,he']
  exact cancel_parity _ _ _ _ _ _ _ _ he


end Classify

end RankCompetition.NR01.Gale
