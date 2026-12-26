module

public import RankCompetition.NR01.GaleRaw

/-!
Read each pair of column masks as a cut of three distinct labels. Either orientation of a valid cut can be tested.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale

def belongs (x y i j : ℕ) : Bool := (x == i && y == j) || (x == j && y == i)

def pairCheck (s x y a b c : ℕ) : Bool :=
  decide (a < b) && decide (b < c) && decide (c < 9) &&
  ((s.testBit a == s.testBit b && s.testBit b == s.testBit c &&
     belongs x y ((1 <<< a) ||| (1 <<< c)) (1 <<< b)) ||
   (s.testBit a == s.testBit b && s.testBit b != s.testBit c &&
     belongs x y ((1 <<< b) ||| (1 <<< c)) (1 <<< a)) ||
   (s.testBit a != s.testBit b && s.testBit b == s.testBit c &&
     belongs x y ((1 <<< a) ||| (1 <<< b)) (1 <<< c)))

def checkCut (z : Roster) (q m : ℕ) : Bool :=
  let x := column q m
  let y := column q (128+m)
  let top := x ||| y
  let c := top.log2
  let two := top ^^^ (1 <<< c)
  let b := two.log2
  let a := (two ^^^ (1 <<< b)).log2
  pairCheck z.sign x y a b c

theorem unpack_one (a : Label) : unpack (1 <<< a.val) = {a} := by
  ext i
  rw [in_unpack,Nat.shiftLeft_eq,one_mul,Nat.testBit_two_pow,Finset.mem_singleton,
    decide_eq_true_eq,Fin.ext_iff]
  exact eq_comm

theorem belongs_sound {x y : ℕ} {P : Face → Face → Prop}
    {a b c : Label} (h :
      belongs x y ((1 <<< a.val) ||| (1 <<< b.val)) (1 <<< c.val))
    (hp : P {a,b} {c}) :
    P (unpack x) (unpack y) ∨ P (unpack y) (unpack x) := by
  simp only [belongs,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    simpa only [unpack_join,unpack_one,singleton_union] using hp
  right
  simpa only [unpack_join,unpack_one,singleton_union] using hp

theorem check_ok {z : Roster} {x y a b c : ℕ} (h : pairCheck z.sign x y a b c) :
    Cut z.color (unpack x) (unpack y) ∨ Cut z.color (unpack y) (unpack x) := by
  simp only [pairCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,
    beq_iff_eq,bne_iff_ne] at h
  obtain ⟨⟨⟨hab,hbc⟩,hc⟩,h⟩ := h
  let A : Label := ⟨a,by omega⟩
  let B : Label := ⟨b,by omega⟩
  let C : Label := ⟨c,hc⟩
  rcases h with (⟨⟨he,hf⟩,hg⟩|⟨⟨he,hf⟩,hg⟩)|⟨⟨he,hf⟩,hg⟩
  · apply belongs_sound (a:=A) (b:=C) (c:=B) hg
    exact ⟨A,B,C,hab,hbc,.inl ⟨he,hf,rfl,rfl⟩⟩
  · apply belongs_sound (a:=B) (b:=C) (c:=A) hg
    exact ⟨A,B,C,hab,hbc,.inr (.inl ⟨he,hf,rfl,rfl⟩)⟩
  apply belongs_sound (a:=A) (b:=B) (c:=C) hg
  exact ⟨A,B,C,hab,hbc,.inr (.inr ⟨he,hf,rfl,rfl⟩)⟩

end RankCompetition.NR01.Gale
