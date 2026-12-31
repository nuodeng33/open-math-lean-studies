import PFExterior

namespace PFBridge.Ext

theorem bits_append (p q : Form) : bits (p ++ q) = (bits p ^^^ bits q) := by
  induction p with
  | nil => exact (Nat.zero_xor (bits q)).symm
  | cons a p ih => rw [List.cons_append,bits,ih,bits,Nat.xor_assoc]

theorem mask_iff (a b i : Nat) :
    (a &&& b = 0 ∧ a ||| b = i) ↔ (a &&& i = a ∧ b = a ^^^ i) := by
  constructor
  · rintro ⟨hab,rfl⟩
    constructor
    · rw [Nat.and_or_distrib_left, Nat.and_self, hab, Nat.or_zero]
    · apply Nat.eq_of_testBit_eq
      intro k
      have h := congrArg (fun x : Nat => x.testBit k) hab
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at h ⊢
      cases ha : a.testBit k <;> cases hb : b.testBit k <;> simp_all
  · rintro ⟨hai,rfl⟩
    constructor
    · rw [Nat.and_xor_distrib_left, Nat.and_self, hai, Nat.xor_self]
    · apply Nat.eq_of_testBit_eq
      intro k
      have h := congrArg (fun x : Nat => x.testBit k) hai
      simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor] at h ⊢
      cases ha : a.testBit k <;> cases hi : i.testBit k <;> simp_all

theorem mask_coeff (a i : Nat) (p : Form) :
    coeff i (mulOne a p) =
      if a &&& i = a then coeff (a ^^^ i) p else false := by
  induction p with
  | nil => simp [mulOne, coeff]
  | cons b p ih =>
    have one : mulOne a (b::p) =
        if a &&& b = 0 then (a ||| b) :: mulOne a p else mulOne a p := by
      by_cases h : a &&& b = 0 <;> simp [mulOne, h]
    have iff := mask_iff a b i
    rw [one]
    by_cases h : a &&& b = 0 <;> by_cases w : a &&& i = a <;>
      simp [h,w] at iff <;> simp [h,w,coeff,ih,iff]

theorem mulOne_congr (a : Nat) {p q : Form} (h : bits p = bits q) :
    bits (mulOne a p) = bits (mulOne a q) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [bits_coeff,bits_coeff,mask_coeff,mask_coeff,coeff_congr h]

theorem cup_right_congr (a : Form) {p q : Form} (h : bits p = bits q) :
    bits (a ⬝ p) = bits (a ⬝ q) := by
  induction a with
  | nil => rfl
  | cons a u ih =>
    change bits (mulOne a p ++ u ⬝ p) = bits (mulOne a q ++ u ⬝ q)
    rw [bits_append,bits_append,ih,mulOne_congr a h]

theorem cup_append (a p q : Form) :
    bits (a ⬝ (p ++ q)) = (bits (a ⬝ p) ^^^ bits (a ⬝ q)) := by
  induction a with
  | nil => simp [cup,bits]
  | cons a u ih =>
    have hh : mulOne a (p ++ q) = mulOne a p ++ mulOne a q := List.filterMap_append
    change bits (mulOne a (p++q) ++ u ⬝ (p++q)) =
           (bits (mulOne a p ++ u ⬝ p) ^^^ bits (mulOne a q ++ u ⬝ q))
    simp only [hh,bits_append,ih]
    rw [Nat.xor_assoc,← Nat.xor_assoc (bits (mulOne a q)),Nat.xor_comm (bits (mulOne a q)), Nat.xor_assoc, Nat.xor_assoc]


theorem singleton_comm (x y : Nat) : mulOne x [y] = mulOne y [x] := by
  simp [mulOne,List.filterMap_cons,Nat.and_comm x y,Nat.or_comm x y]

theorem cup_comm (p q : Form) : bits (p ⬝ q) = bits (q ⬝ p) := by
  induction p with
  | nil =>
    induction q with
    | nil => rfl
    | cons b q ih =>
      change bits ([] ⬝ q) = bits (mulOne b [] ++ q ⬝ [])
      rw [ih,bits_append]
      exact (Nat.zero_xor _).symm
  | cons a p ih =>
    change bits (mulOne a q ++ p ⬝ q) = bits (q ⬝ ([a] ++ p))
    rw [bits_append,ih,cup_append]
    suffices bits (mulOne a q) = bits (q ⬝ [a]) by rw [this]
    clear ih
    induction q with
    | nil => rfl
    | cons b q hq =>
      have hh : mulOne a (b::q) = mulOne a [b] ++ mulOne a q := by
        exact List.filterMap_append (l := [b])
      rw [hh,bits_append,hq,singleton_comm]
      exact (bits_append _ _).symm

theorem cup_left_congr (a : Form) {p q : Form} (h : bits p = bits q) :
    bits (p ⬝ a) = bits (q ⬝ a) := by
  rw [cup_comm p a,cup_comm q a,cup_right_congr a h]

theorem singleton_assoc (x y z : Nat) :
    mulOne x (mulOne y [z]) = mulOne x [y] ⬝ [z] := by
  have h : (y &&& z = 0 ∧ x &&& (y ||| z) = 0) ↔
      (x &&& y = 0 ∧ (x ||| y) &&& z = 0) := by
    rw [Nat.and_or_distrib_left,Nat.and_or_distrib_right,
      Nat.or_eq_zero_iff,Nat.or_eq_zero_iff]
    exact ⟨fun a => ⟨a.2.1, a.2.2, a.1⟩, fun b => ⟨b.2.2,b.1,b.2.1⟩⟩
  by_cases s : y &&& z = 0 <;> by_cases t : x &&& y = 0 <;>
    simp [s,t] at h <;> simp [mulOne,cup,List.filterMap_cons,s,t,h,Nat.or_assoc]

theorem cup_assoc (p q r : Form) : p ⬝ (q ⬝ r) = (p ⬝ q) ⬝ r := by
  have add1 (x y z : Form) : (x++y) ⬝ z = (x ⬝ z) ++ (y ⬝ z) := List.flatMap_append
  have add2 (x : Nat) (y z : Form) : mulOne x (y++z) = mulOne x y ++ mulOne x z :=
    List.filterMap_append
  induction p with
  | nil => rfl
  | cons a p ih =>
    change mulOne a (q ⬝ r) ++ p ⬝ (q ⬝ r) = (mulOne a q ++ p ⬝ q) ⬝ r
    rw [ih,add1]
    suffices mulOne a (q ⬝ r) = mulOne a q ⬝ r by rw [this]
    clear ih
    induction q with
    | nil => rfl
    | cons b q ih =>
      change mulOne a (mulOne b r ++ q ⬝ r) = mulOne a ([b] ++ q) ⬝ r
      rw [add2,add2,add1,ih]
      suffices mulOne a (mulOne b r) = mulOne a [b] ⬝ r by rw [this]
      clear ih
      by_cases hab : a &&& b = 0
      · have one : mulOne a [b] = [a ||| b] := by simp [mulOne,hab]
        rw [one]
        induction r with
        | nil => rfl
        | cons c r ih =>
          have hc := singleton_assoc a b c
          rw [one] at hc
          change mulOne a (mulOne b ([c] ++ r)) = [a ||| b] ⬝ (c::r)
          rw [add2,add2,hc,ih]
          by_cases e : (a ||| b) &&& c = 0 <;> simp [cup,mulOne,List.filterMap_cons,e]
      · have one : mulOne a [b] = [] := by simp [mulOne,hab]
        rw [one]
        induction r with
        | nil => rfl
        | cons c r ih =>
          have hc := singleton_assoc a b c
          rw [one] at hc
          change mulOne a (mulOne b ([c] ++ r)) = [] ⬝ (c::r)
          rw [add2,add2,hc,ih]
          rfl

end PFBridge.Ext
