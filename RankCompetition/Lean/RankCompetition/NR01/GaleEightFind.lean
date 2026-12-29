module

public import RankCompetition.NR01.GaleEightReach

/-! A marked cycle yields a route on the signed cut table. All comparisons
are carried out on the original label set, including for repeated slopes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

variable {m n d q x y a b c r : ℕ} {z : Roster}

theorem decoded_bit (i : Label m) (u : ℕ) :
    i ∈ decode m u ↔ u.testBit i.val := by simp [decode]

theorem decoded_union (m x y : ℕ) :
    decode m (x ||| y) = decode m x ∪ decode m y := by
  ext i
  simp [decoded_bit,Nat.testBit_or]

theorem decoded_single (a : Label m) : decode m (1 <<< a.val) = {a} := by
  ext i
  rw [decoded_bit,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,mem_singleton,
    decide_eq_true_eq,Fin.ext_iff]
  exact eq_comm

theorem choose_cut {P : Face m → Face m → Prop} {i j k : Label m}
    (h : belongs x y ((1 <<< i.val) ||| (1 <<< j.val)) (1 <<< k.val))
    (hp : P {i,j} {k}) :
    P (decode m x) (decode m y) ∨ P (decode m y) (decode m x) := by
  simp only [belongs,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    simpa only [decoded_union,decoded_single,singleton_union] using hp
  right
  simpa only [decoded_union,decoded_single,singleton_union] using hp

theorem cut_test (hc : c < m) (h : pairCheck z.sign x y a b c) :
    Cut (ink m z) (decode m x) (decode m y) ∨ Cut (ink m z) (decode m y) (decode m x) := by
  simp only [pairCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨hab,hbc⟩,_⟩,h⟩ := h
  let A : Label m := ⟨a,by omega⟩
  let B : Label m := ⟨b,by omega⟩
  let C : Label m := ⟨c,hc⟩
  rcases h with (⟨⟨he,hf⟩,hg⟩|⟨⟨he,hf⟩,hg⟩)|⟨⟨he,hf⟩,hg⟩
  · apply choose_cut (i:=A) (j:=C) (k:=B) hg
    exact ⟨A,B,C,hab,hbc,.inl ⟨he,hf,rfl,rfl⟩⟩
  · apply choose_cut (i:=B) (j:=C) (k:=A) hg
    exact ⟨A,B,C,hab,hbc,.inr (.inl ⟨he,hf,rfl,rfl⟩)⟩
  apply choose_cut (i:=A) (j:=B) (k:=C) hg
  exact ⟨A,B,C,hab,hbc,.inr (.inr ⟨he,hf,rfl,rfl⟩)⟩

theorem validSmall.width (hv : validSmall m z q) : m ≤ 9 :=
  of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).1

theorem validSmall.table (hv : validSmall m z q) : valid z q :=
  (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hv).1).2

theorem validSmall.cut (hv : validSmall m z q) (hr : r < 127) :
    let X := decode m (column q r)
    let Y := decode m (column q (128+r))
    Cut (ink m z) X Y ∨ Cut (ink m z) Y X := by
  have hc := of_decide_eq_true (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp hv).2 r (List.mem_range.mpr hr))
  have ht := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (validSmall.table hv)).2 r (List.mem_range.mpr hr)
  unfold checkCut at ht
  exact cut_test hc ht

theorem restricted (hm : m ≤ 9) (h : unpack x ⊆ unpack y) :
    decode m x ⊆ decode m y := by
  intro i hi
  rw [decoded_bit] at hi ⊢
  let j : Fin 9 := Fin.castLE hm i
  exact (in_unpack (i:=j)).mp (h ((in_unpack (i:=j)).mpr hi))

def locate (z : Roster) (F : Face m) : ℕ :=
  if h : ∃ j < z.size, F = decode m (z.entry j) then h.choose else 0

def position (z : Roster) (f : Fin n → Face m) (i : ℕ) :=
  if h : i < n then locate z (f ⟨i,h⟩) else 0

variable [NeZero n] {f : Fin n → Face m} {i j k : ℕ}

namespace Pattern

variable (h : Pattern z f)

include h

theorem selected (hi : i < n) :
    position z f i < z.size ∧ f ⟨i,hi⟩ = decode m (z.entry (position z f i)) := by
  have hx := h.eligible ⟨i,hi⟩
  rw [position,dite_eq_left hi,locate,dite_eq_left hx]
  exact hx.choose_spec

theorem distinct (hi : i < n) (hj : j < n) (he : position z f i = position z f j) : i = j := by
  have hu := (h.selected hi).2
  rw [he] at hu
  exact congrArg Fin.val (h.inj (hu.trans (h.selected hj).2.symm))

theorem nearby (hi : i+1 < n) :
    change f ⟨i,by omega⟩ =
    decode m (z.entry (position z f i) ||| z.entry (position z f (i+1))) := by
  have he : (⟨i,by omega⟩ : Fin n) + 1 = ⟨i+1,hi⟩ := by
    apply Fin.ext
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega)]
    exact Nat.mod_eq_of_lt (show i+1 < n by omega)
  rw [change,he,decoded_union,← (h.selected (by omega : i < n)).2,← (h.selected hi).2]

theorem joint_edge (hm : m ≤ 9) (hi : i+1 < n)
    (hx : unpack x ⊆ joint z (position z f i) (position z f (i+1))) :
    decode m x ⊆ change f ⟨i,by omega⟩ := by
  rw [h.nearby hi]
  apply restricted hm
  rw [unpack_join]
  exact hx

theorem route (hv : validSmall m z q) (hd : d < n) :
    Path.Route (tape z q) d (position z f) := by
  refine ⟨fun i hi => (h.selected (hi.trans_lt hd)).1.trans_le (valid_low (validSmall.table hv)),
    fun _ hi _ hj => h.distinct (hi.trans_lt hd) (hj.trans_lt hd),?_,?_⟩
  · intro i k hi hk ht
    have hk' := hk.trans_lt hd
    have hh := last_tape (validSmall.table hv) (h.selected hk').1 ht
    have hs := h.joint_edge (validSmall.width hv) (by omega : i+1 < n) hh
    rw [← (h.selected hk').2] at hs
    have he : (⟨i,by omega⟩ : Fin n) + 1 = ⟨i+1,by omega⟩ := by
      apply Fin.ext
      rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt (show 1 < n by omega)]
      exact Nat.mod_eq_of_lt (show i+1 < n by omega)
    exact h.outside _ _ (by simp [Fin.ext_iff];omega) (by rw [he];simp [Fin.ext_iff];omega) hs
  intro r a b i k hr hab hb hi hk ha ht hu hw
  have hp : Avoids f (decode m (column q r)) (decode m (column q (128+r))) := by
    rcases validSmall.cut hv hr with hc|hc
    · exact (h.separation _ _ hc).1
    exact (h.separation _ _ hc).2
  have hk' := hk.trans_lt hd
  have hlast : decode m (column q (128+r)) ⊆ change f ⟨k,hk'⟩ := by
    have he := second_tape hr hw
    rw [joint,union_self] at he
    exact (restricted (validSmall.width hv) he).trans (by rw [← (h.selected hk').2];exact subset_union_left)
  exact hp ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨i,by omega⟩ ⟨k,hk'⟩ hab hb (by exact Nat.lt_of_succ_lt hi)
    (h.joint_edge (validSmall.width hv) (by omega : a+1 < n) (first_tape hr ha))
    (h.joint_edge (validSmall.width hv) (by omega : b+1 < n) (second_tape hr ht))
    (h.joint_edge (validSmall.width hv) (by omega : i+1 < n) (first_tape hr hu))
    hlast

end Pattern

end RankCompetition.NR01.Gale.Small
