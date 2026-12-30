import PairedEndpoints.Small

namespace PairedEndpoints

def agrees (n s : Nat) (r : List Nat) (e : List Nat) : Bool :=
  e.all fun x => (r.countP fun y => s*y%n == x) == 1

def hit (n b c k : Nat) (e f : List Nat) : Bool :=
  let x := [1,b,2*c,2*lastEven n b c]
  let y := [1+n/2,b+n/2,2*k,2*lastEven n b k]
  (List.range n).any fun s => s%2 == 1 &&
    ((agrees n s x e && agrees n s y f) || (agrees n s x f && agrees n s y e))

def representative (n b c k : Nat) : Bool :=
  (n == 32 &&
   (hit n b c k [1,2,8,21] [4,5,6,17] ||
    hit n b c k [1,2,10,19] [3,4,8,17])) ||
  (n == 64 && hit n b c k [61,1,58,8] [29,33,30,36])

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 2048 in
theorem listed_representative {n b c k : Nat} (h : listed n b c k = true) :
    representative n b c k = true := by
  simp only [listed, apart, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · rcases h with ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> decide +kernel
  · rcases h with (⟨(rfl|rfl), (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ |
      ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩) |
      ⟨rfl, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ <;> decide +kernel

theorem classify_short {n b c k : Nat} (hn : n = 8 ∨ n = 16 ∨ n = 32 ∨ n = 64)
    (hb : b < n) (hc : c < n/2) (hk : k < n/2)
    (ha : allowed n b c k = true) (hm : ambiguous n b c k = true) :
    representative n b c k = true :=
  listed_representative ((small_iff hn hb hc hk).mp ⟨ha, hm⟩)

end PairedEndpoints
