import KSFinalDyFlat

namespace KSFinal
noncomputable section
namespace Dyadic
open Polynomial CycleRead

namespace Fermat


open Letter
variable {a : ℕ} {S : Word}

def multiplier (b : Bool) : ℤ := if b then -1 else 1

def entry (a : ℕ) : Letter → ℤ
  | half => 2^(a+1)
  | node b e j => multiplier b * 2^(a-e)*5^j

def total (a : ℕ) (S : Word) : ℤ := (S.map (entry a)).sum

theorem bit_entry (a : ℕ) (x : Letter) (h : live a x) :
    chargeB a x = 1 + (entry a x:ZMod 2) := by
  have h2 : (2:ZMod 2)=0 := by decide +kernel
  have h5 : (5:ZMod 2)=1 := by decide +kernel
  have hm (b : Bool) : (multiplier b:ZMod 2)=1 := by cases b <;> decide +kernel
  cases x with
  | half => simp [chargeB,entry,h2]
  | node b e j =>
    have hh := h.1
    simp only [entry,chargeB,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,h2,h5,hm]
    by_cases he : e=a
    · subst e;simp [two_zero]
    simp [he,zero_pow (show a-e≠0 by omega)]

theorem bit_total (h : ∀ x∈S, live a x) :
    (val a S).2 = (S.card:ZMod 2)+(total a S:ZMod 2) := by
  induction S using Multiset.induction_on with
  | empty => simp [val,total]
  | @cons x S ih =>
    obtain ⟨hx,hs⟩ := Multiset.forall_mem_cons.mp h
    rw [val_cons,Prod.snd_add,ih hs,Multiset.card_cons]
    change chargeB a x + _ = _
    rw [bit_entry a x hx]
    simp only [total,Multiset.map_cons,Multiset.sum_cons,Int.cast_add,Nat.cast_add,Nat.cast_one]
    abel

theorem bit_vanish (h : ∀ x∈S, live a x) (hl : 2∣S.card)
    (ht : (2:ℤ)^(a+2)∣total a S) : (val a S).2=0 := by
  obtain ⟨p,hp⟩ := hl
  obtain ⟨q,hq⟩ := ht
  rw [bit_total h,hp,hq]
  have h2 : (2:ZMod 2)=0 := by decide +kernel
  simp [h2]

/-- For actual even Fermat tuples the self-dual bit vanishes.
    The polynomial alone would not suffice on arbitrary multisets. -/
theorem even_tuple (h : ∀ x∈S, live a x) (hl : 2∣S.card)
    (ht : (2:ℤ)^(a+2)∣total a S) :
    Makes a S ↔ (val a S).1=0 := by
  rw [exact_makes h]
  exact ⟨fun he => congrArg Prod.fst he,fun he => Prod.ext he (bit_vanish h hl ht)⟩

theorem lone_half (a : ℕ) :
    (val a (atom half)).1 = 0 ∧ ¬ Makes a (atom half) := by
  rw [val_atom]
  refine ⟨rfl,fun h => ?_⟩
  have hh := makes_zero h
  have h1 := congrArg Prod.snd hh
  rw [val_atom] at h1
  exact one_ne_zero (show (1:ZMod 2)=0 from h1)

end Fermat

end Dyadic
end
end KSFinal
