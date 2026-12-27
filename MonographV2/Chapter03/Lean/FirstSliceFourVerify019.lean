module
public import FirstSliceFold019
public import FirstSliceBundle019

/-! A single packed reduction certifies four scalar combinations. Each
projection is again an ordinary Good row and may be used at any later step.
All masks and the candidate remainder are checked by integer equalities. -/

@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Four
open Short
set_option maxHeartbeats 1100000
set_option maxRecDepth 24000

structure Kit (s : Scheme) (m t q : ℕ) : Prop where
  prime : s.p = 31
  five : Mask (4*s.dim) 31 m
  six : Mask (4*s.dim) 63 t
  eleven : Small q 2047

variable {s : Scheme} {m t q mark x v : ℕ}

def check (m q z v : ℕ) : Bool :=
  let w := (z-v)/31
  Nat.beq (v &&& m) v && Nat.beq (w &&& q) w && Nat.beq (31*w+v) z

def Done (s : Scheme) (v : ℕ) : Prop := Small v 31 ∧ Zero s v

theorem checked (kit : Kit s m t q) {z : ℕ} (hz : Zero s z) (v : ℕ)
    (hc : check m q z v = true) : Done s v := by
  simp only [check,Bool.and_eq_true,Nat.beq_eq] at hc
  obtain ⟨⟨hv,hw⟩,he⟩ := hc
  have sv := small_mask v kit.five.small
  rw [hv] at sv
  have sw := small_mask ((z-v)/31) kit.eleven
  rw [hw] at sw
  refine ⟨sv,?_⟩
  intro A _ hp b ho j hj
  have e := hz hp b ho j hj
  have hp' : ((31:ℕ):A)=0 := by simpa only [kit.prime] using hp
  rw [←he] at e
  unfold fourDot at e
  simp only [cell_lin 31 sw sv (by decide : 31*2047+31<R),Nat.cast_add,Nat.cast_mul,
    hp',zero_mul,zero_add] at e
  exact e

theorem verify (kit : Kit s m t q) (gs : Work s) (n : gs.length≤520) (v : ℕ)
    (hc : check m q (total m t gs) v = true) : Done s v :=
  checked kit (totalSound kit.prime kit.five kit.six gs n).2 v hc

structure Chunk (s : Scheme) where
  value : ℕ
  done : Done s value

def subsum : List (Chunk s) → ℕ
  | [] => 0
  | h::tail => h.value + subsum tail

theorem sumChunks (xs : List (Chunk s)) (n : xs.length≤2048) :
    Small (subsum xs) (xs.length * 31) ∧ Zero s (subsum xs) := by
  induction xs with
  | nil =>
    rw [subsum,List.length_nil,Nat.zero_mul]
    exact ⟨small_zero,zero0 s⟩
  | cons h xs ih =>
    rw [List.length_cons] at n
    obtain ⟨hb,hz⟩ := ih (by omega)
    have lim : 31+xs.length*31<R := by unfold R;omega
    rw [subsum,List.length_cons,show (xs.length+1)*31=31+xs.length*31 by omega]
    exact ⟨sumSmall h.done.1 hb lim,sumZero h.done.1 hb lim h.done.2 hz⟩

theorem merge (kit : Kit s m t q) (xs : List (Chunk s)) (n : xs.length≤2048) (v : ℕ)
    (hc : check m q (subsum xs) v = true) : Done s v :=
  checked kit (sumChunks xs n).2 v hc

/-! The expanded weights are checked by the same theorem as any explicit
weights. No claim about the packing algorithm is an input to that proof. -/
def inflate (x : ℕ) : ℕ :=
  let x := (x ||| (x <<< 1408)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 704)) &&& 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 352)) &&& 0xffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ffffffffffffffffffffffffffffffffffffffff
  let x := (x ||| (x <<< 176)) &&& 0xffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff00000000000000000000000000000000000000000000ffffffffffffffffffff
  let x := (x ||| (x <<< 88)) &&& 0xffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff0000000000000000000000ffffffffff
  let x := (x ||| (x <<< 44)) &&& 0xfffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff00000000000fffff
  let x := (x ||| (x <<< 22)) &&& 0x3ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff000003ff
  let x := (x ||| (x <<< 11)) &&& 0x1f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f001f
  x

theorem extractCell (hm : Bundle.Window s.dim mark) (hv : Small v 31)
    (i j : ℕ) (hi : i<s.dim) (hj : j<4) :
    digit (Bundle.extract mark (16*j) v) i = cell v (4*i+j) := by
  rw [Bundle.slot hm (by omega : 16*j+5≤64) _ _ hi]
  have e := Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hv (4*i+j)))
  rw [readCell _ _ _ hj] at e
  rw [readCell _ _ _ hj]
  unfold cell at e ⊢
  rw [Nat.mod_mod_of_dvd _ (by decide : 32∣R)] at e
  rw [pow_mul]
  exact e

theorem recover (hm : Bundle.Window s.dim mark) (hv : Done s v)
    (j : ℕ) (hj : j<4) : Good s (Bundle.extract mark (16*j) v) := by
  have hb : Bound (Bundle.extract mark (16*j) v) U := by
    intro i
    rw [Bundle.extract,digit_and]
    exact Nat.le_trans Nat.and_le_right ((hm.bound i).trans (by decide))
  refine ⟨hb,?_⟩
  intro A _ hp b ho
  rw [dot_sum,←hv.2 hp b ho j hj]
  unfold fourDot
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [extractCell hm hv.1 _ _ i.isLt hj]

theorem pushMask {xs : List ℕ} (hm : Bundle.Window s.dim mark)
    (he : x &&& mark=x) (h : Good s x) (rest : ValidCells s xs) :
    ValidCells s (x::xs) :=
  push (bound_mask hm.bound he) h rest

#print axioms verify
#print axioms merge
#print axioms recover
#print axioms pushMask
end MultiplicationBudget.BReflection.TransferWide.Packet.Four
