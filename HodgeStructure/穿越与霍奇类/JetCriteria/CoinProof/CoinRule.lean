import CoinWord
namespace CoinRule
open CoinWord

def spread (m r a : Nat) : List Nat :=
  ((List.range r).map (fun j => a+j*(m/r))) ++ [m-r*a]

inductive Made (m : Nat) : List Nat → Prop where
  | empty : Made m []
  | pair (a : Nat) (ha : 0<a) (hb : a<m) : Made m [a,m-a]
  | center (a : Nat) (ha : 0<a) (hb : 2*a=m) : Made m [a]
  | distribution (r a : Nat) (hr : 0<r) (hm : r≤m) (hd : m%r=0)
        (ha : 0<a) (hb : a<m/r) : Made m (spread m r a)
  | add {u v : List Nat} (hu : Made m u) (hv : Made m v) : Made m (u++v)
  | cancel {u v : List Nat} (huv : Made m (u++v)) (hv : Made m v) : Made m u
  | perm {u v : List Nat} (hu : Made m u) (h : u.Perm v) : Made m v

theorem opposite {m a : Nat} (p : List Nat) (ha : 0<a) (hb : a<m) :
    value m p (m-a)=value m p a := by
  unfold value small
  rw [Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt (show m-a<m by omega),
    Nat.sub_sub_self (show a≤m by omega), Nat.min_comm]

theorem bit (m a : Nat) (p : List Nat) : value m p a < 2 := by
  unfold value
  split <;> decide

theorem spreadZero {m r a : Nat} {p : List Nat} (hz : zeroRelations m p=true)
    (hr : 0<r) (hm : r≤m) (hd : m%r=0) (ha : 0<a) (hb : a<m/r) :
    residue m p (spread m r a)=0 := by
  have hab : r*a<m := by
    rw [Nat.mul_comm]
    have h := (Nat.lt_div_iff_mul_lt hr).mp hb
    omega
  have hpos : 0<r*a := Nat.mul_pos hr ha
  simp only [zeroRelations, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hz
  have h := hz.2 (r-1) (by omega)
  simp only [Nat.sub_add_cancel hr,hd,bne_self_eq_false,Bool.false_or,List.all_eq_true,List.mem_range,beq_iff_eq] at h
  have h' := h a hb
  unfold spread
  rw [concat, h']
  have hbit := bit m (r*a) p
  simp only [residue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
    opposite p hpos hab]
  omega

theorem permSum {u v : List Nat} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons, List.sum_cons, ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ik => exact ih.trans ik

theorem madeZero {m : Nat} {p w : List Nat} (hz : zeroRelations m p=true)
    (hw : Made m w) : residue m p w=0 := by
  induction hw with
  | empty => rfl
  | pair a ha hb =>
    simp only [residue, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      opposite p ha hb]
    omega
  | center a ha hb =>
    have hv : a<m := by omega
    have hs : small m a=a := by
      unfold small
      rw [Nat.mod_eq_of_lt hv]
      omega
    have hp : a∉p := by
      simp only [zeroRelations, Bool.and_eq_true, List.all_eq_true,decide_eq_true_eq] at hz
      intro hc
      have h := (hz.1 a hc).2
      omega
    simp [residue,value,hs,hp]
  | distribution r a hr hm hd ha hb => exact spreadZero hz hr hm hd ha hb
  | add _ _ iu iv => rw [concat,iu,iv]
  | cancel _ _ iuv iv =>
    rw [concat,iv] at iuv
    unfold residue at *
    omega
  | perm _ h ih =>
    unfold residue at *
    rw [←permSum (h.map (value m p))]
    exact ih

theorem excluded {m : Nat} {p w : List Nat} (h : test m p w=true) :
    balanced m w=true ∧ ¬ Made m w := by
  simp only [test, Bool.and_eq_true, beq_iff_eq] at h
  exact ⟨h.1.1, fun hw => by have := madeZero h.1.2 hw; omega⟩

end CoinRule
