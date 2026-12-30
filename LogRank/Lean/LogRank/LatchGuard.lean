module

public import LogRank.LatchHead

/-! Protect the distinguished bit against two different local
slopes on any prescribed pair of word classes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Latch

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t u R : ℕ}
variable {A B : Finset Y} {U : Submodule ℝ (Y → ℝ)} {x : X} {g : Y → Bool}

open LogRank.Bracket

variable [Fintype X] [Fintype Y]

def Safe (f : X → Y → Bool) (A B : Finset Y) (b c : Fin t → Bool) (n : ℕ)
    (p : Fin (t+1) → X) :=
  (bitMatrix f).row (p 0) ∉ conflict f
    (fiber f A (Fin.tail p) b) (fiber f B (Fin.tail p) c) n

theorem guard (hc : Stable f d a) (hr : 64 ≤ (bitMatrix f).rank)
    (hr' : (bitMatrix f).rank < 2^h) (ht : t ≤ (bitMatrix f).rank)
    (ha : 8*(h*(fee u t+2+(k+1))) ≤ a)
    (hA : Fintype.card Y ≤ (bitMatrix f).rank^u*A.card)
    (hB : Fintype.card Y ≤ (bitMatrix f).rank^u*B.card)
    (b c : Fin t → Bool) :
    let r := (bitMatrix f).rank
    (univ.filter fun p => ¬Safe f A B b c (r^(fee u t+3)) p).card*r^k ≤
      Fintype.card X^(t+1) := by
  let r := (bitMatrix f).rank
  let e := fee u t
  let L := e+2+(k+1)
  have hh : 0 < h := Nat.pos_of_ne_zero fun hz => by rw [hz,pow_zero] at hr';omega
  have hl : h*L ≤ a := by change 8*(h*L) ≤ a at ha;omega
  have he : L ≤ a := (Nat.le_mul_of_pos_left _ hh).trans hl
  let D := fun p : Fin t → X => univ.filter fun x => (bitMatrix f).row x ∈
    conflict f (fiber f A p b) (fiber f B p c) (r^(e+3))
  have hd (p) (hp : p ∉ fails f A b (r^e)) (hp' : p ∉ fails f B c (r^e)) :
      r^(k+1)*(D p).card ≤ Fintype.card X := by
    have h₁ : Fintype.card Y ≤ r^e*(fiber f A p b).card :=
      not_lt.mp fun h => hp (mem_filter.mpr ⟨mem_univ _,h⟩)
    have h₂ : Fintype.card Y ≤ r^e*(fiber f B p c).card :=
      not_lt.mp fun h => hp' (mem_filter.mpr ⟨mem_univ _,h⟩)
    have hu := escape hc hr hr' (k:=L) (by unfold L;omega) ha h₁ h₂
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by unfold r;omega)
      (show k+1 ≤ L by unfold L;omega))).trans hu.le
  have hm := conditional (D:=D) (by omega) (tail hc hr ht he hA b) (tail hc hr ht he hB c) hd
  simpa [Safe,D,r,e] using hm

end LogRank.Latch
