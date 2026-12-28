module

public import LogRank.ProbeObstruction

/-! On these examples, even using all the signed-column choices
of a maximal dissociated family cannot yield a small dimension.
Only the restriction to actual columns on the first side matters. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}
  {T S : Finset Y} {a : Y → Bool} {t : ℕ}

variable {q l : ℕ}

variable [Fintype X] [Fintype Y]

omit [Fintype X] [Fintype Y] in
theorem actual (f : X → Y → Bool) (b : Bool) (S : Finset Y) :
    Pins f (tests f b S) 1 := by
  intro x i
  let j := (axis S i).2.val
  refine ⟨{j},(card_singleton _).le,fun x' hx => ?_⟩
  have he := hx j (mem_singleton_self _)
  simp only [tests,Function.comp_apply,left]
  rw [he]

theorem direct (hy : 2^t ≤ Fintype.card Y) (hs : Full f t)
    (hg : Guards f b (together f b U V)) (hp : Pins f U 1)
    (hd : Dim (together f b U V) d) :
    t ≤ 2*fee m d+2 := by
  by_cases ht : 1*(height (m+1)*d+1)+2 ≤ t
  · exact power_test (hy.trans (column_bound hg hp hd hs ht))
  have hu := Nat.mul_le_mul_right (height (m+1)*d+1) (height_pos (m+1))
  unfold fee
  omega

def logLength (f : X → Y → Bool) (b : Bool) :=
  height (2*lengthCap (colorMatrix f b).rank + 1)

theorem every_signed [DecidableEq Y] (hy : 2^t ≤ Fintype.card Y) (hs : Full f t)
    (hS : Free (colorMatrix f b) S) {P N : Y → Finset Y}
    (he : Spans (colorMatrix f b) S P N)
    (hd : Dim (together f b (tests f b S) (signs P N S)) d) :
    t ≤ 2*(logLength f b*(logLength f b*d+1))+2 := by
  have hu := direct hy hs (split_signs he).guards (actual f b S) hd
  have hm := height_mono (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hS.card) 1)
  exact hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
    (Nat.mul_le_mul hm (Nat.add_le_add_right (Nat.mul_le_mul_right d hm) 1))) 2)

end LogRank.Literals
