/-! Exact capacity of a sequence of blocks touching an occupied vertex. -/
namespace ChargePackets

inductive Sizes (L : Nat) : Nat → Nat → Prop
  | zero : Sizes L 0 1
  | more {k n d} (h : Sizes L k n) (c : d+1 ≤ L) : Sizes L (k+1) (n+d)

theorem size_bound {L k n : Nat} (h : Sizes L k n) : 1 ≤ n ∧ n ≤ 1+k*(L-1) := by
  induction h with
  | zero => simp
  | more _ c ih => rw [Nat.succ_mul]; omega

theorem realize (L k n : Nat) (hL : 1 ≤ L)
    (hn : 1 ≤ n) (hu : n ≤ 1+k*(L-1)) : Sizes L k n := by
  induction k generalizing n with
  | zero =>
    rw [Nat.zero_mul] at hu
    have h : n=1 := by omega
    rw [h]
    exact .zero
  | succ k ih =>
    rw [Nat.succ_mul] at hu
    let x := min n (1+k*(L-1))
    have hx : 1 ≤ x := by unfold x; omega
    have hy : x ≤ 1+k*(L-1) := by unfold x; omega
    have hc : n-x+1 ≤ L := by unfold x; omega
    have he : x+(n-x)=n := by unfold x; omega
    exact he ▸ (Sizes.more (ih x hx hy) hc)

theorem size_iff (L k n : Nat) (h : 1 ≤ L) :
    Sizes L k n ↔ 1 ≤ n ∧ n ≤ 1+k*(L-1) :=
  ⟨size_bound,fun h1 => realize L k n h h1.1 h1.2⟩

theorem affine_budget (q k : Nat) (h : 2 ≤ q) :
    Sizes q k (q*q) ↔ q+1 ≤ k := by
  rw [size_iff q k (q*q) (by omega)]
  have e : q*q = 1+(q+1)*(q-1) := by
    have h1 : q=(q-1)+1 := by omega
    calc
      q*q = q*((q-1)+1) := by rw [← h1]
      _ = _ := by rw [Nat.mul_add,Nat.add_mul]; simp; omega
  rw [e]
  constructor
  · rintro ⟨_,u⟩
    apply Classical.byContradiction
    intro no
    have b := Nat.mul_lt_mul_of_pos_right (show k < q+1 by omega) (show 0 < q-1 by omega)
    omega
  · intro h1
    have h2 := Nat.mul_le_mul_right (q-1) h1
    omega

end ChargePackets
