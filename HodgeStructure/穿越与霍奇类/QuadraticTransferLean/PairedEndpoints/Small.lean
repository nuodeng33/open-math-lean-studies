import Init

namespace PairedEndpoints

def lastEven (n b c : Nat) : Nat := (n/2 + (n-(1+b))/2 - c)%(n/2)

def total (n a b c d t : Nat) : Nat :=
  a*t%n + b*t%n + c*t%n + d*t%n

def first (n b c i : Nat) : Nat :=
  total n 1 b (2*c) (2*lastEven n b c) (2*i+1)

def second (n b k i : Nat) : Nat :=
  total n (n/2+1) (n/2+b) (2*k) (2*lastEven n b k) (2*i+1)

def allowed (n b c k : Nat) : Bool :=
  b%2 == 1 && b%(n/2) != 1 && b%(n/2) != n/2-1 &&
  0 < c && c ≤ lastEven n b c && 0 < k && k ≤ lastEven n b k

def ambiguous (n b c k : Nat) : Bool :=
  let tests := List.range (n/4)
  let a := first n b c
  let z := second n b k
  tests.all (fun i => a i == z i || a i + z i == 4*n) &&
  !(tests.all (fun i => a i == z i)) &&
  !(tests.all (fun i => a i + z i == 4*n))

def apart (c k u v : Nat) : Bool :=
  (c == u && k == v) || (c == v && k == u)

def listed (n b c k : Nat) : Bool :=
  (n == 64 && ((b == 21 && apart c k 1 26) || (b == 61 && apart c k 4 15))) ||
  n == 32 &&
    (((b == 19 || b == 21) && apart c k 1 2) ||
     (b == 27 && apart c k 6 7) || (b == 29 && apart c k 4 7))

def search (n : Nat) : Bool :=
  (List.range n).all fun b =>
    (List.range (n/2)).all fun c =>
      (List.range (n/2)).all fun k =>
        (allowed n b c k && ambiguous n b c k) == listed n b c k

set_option maxRecDepth 4096 in
set_option maxHeartbeats 10000000 in
theorem exact_small : search 8 = true ∧ search 16 = true ∧ search 32 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
theorem exact_64 : search 64 = true := by
  decide +kernel

theorem small_iff {n b c k : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (hb : b < n) (hc : c < n/2) (hk : k < n/2) :
    (allowed n b c k = true ∧ ambiguous n b c k = true) ↔ listed n b c k = true := by
  have h : search n = true := by
    rcases hn with rfl | rfl | rfl | rfl
    · exact exact_small.1
    · exact exact_small.2.1
    · exact exact_small.2.2
    · exact exact_64
  unfold search at h
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [← Bool.and_eq_true, h b hb c hc k hk]

end PairedEndpoints
