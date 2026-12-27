module

public import LogRank.Strips

/-!
A one-sided rank criterion. At each node the whole choice of which player
sends the next message is made before seeing either private input.
-/

@[expose] public section
set_option autoImplicit false

namespace LogRank

variable {X Y : Type} {r q K R n h d : ℕ}

theorem Thin.mono {f : X → Y → Bool} {s : Finset X} (hs : Thin f r s)
    (hr : r ≤ q) : Thin f q s := Nat.le_trans hs hr

theorem Extracts.mono {P Q : Finset X → Prop} (he : Extracts P K)
    (hp : ∀ s, P s → Q s) {k : ℕ} (hk : K ≤ k) : Extracts Q k := by
  intro s
  obtain ⟨t, ht, hu, hv⟩ := he s
  exact ⟨t, ht, hu.trans (Nat.mul_le_mul_right _ hk), hp _ hv⟩

theorem Direction.mono {f : X → Y → Bool} (hs : Direction f r K) (hr : r ≤ q)
    {k : ℕ} (hk : K ≤ k) : Direction f q k := by
  rcases hs with h | h
  · exact Or.inl (h.mono (fun _ ht => ht.mono hr) hk)
  · exact Or.inr (h.mono (fun _ ht => ht.mono hr) hk)

def AllBelow (r d : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (bitMatrix f).rank ≤ r → Computes f d

def StripStep (r q K : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (bitMatrix f).rank ≤ r → Direction f q K

/-- The charge for an extraction with denominator K is at most
log₂ K plus the cost of a rank index. -/
theorem StripStep.compute (hs : StripStep r q K) (hk : 0 < K)
    (hb : K * (r+1) ≤ 2 ^ h) (next : AllBelow q d) : AllBelow r (h + d) := by
  intro X Y _ _ f hf
  refine computes_of_bounded_tables (s := r) ?_ f hf
  intro n m hn hm g _ _ hg
  have hl : 2 ^ r < (2 : ℕ) ^ (r+1) := pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _)
  exact (hs _ _ g hg).compute hk (by simpa using hn.trans_lt hl)
    (by simpa using hm.trans_lt hl) hb next

def HalfRule (R h : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (bitMatrix f).rank ≤ R → Direction f (((bitMatrix f).rank + 1) / 2) (2 ^ h)

/-- The bound is uniform on all tables under the fixed rank cap R.
There are at most n messages when the rank minus one is at most 2^n,
followed by a base case costing at most three bits. -/
theorem HalfRule.compute_aux (hs : HalfRule R h) (n : ℕ) :
    AllBelow (min R (2^n+1)) (n * (h + height R) + 3) := by
  induction n with
  | zero =>
    intro X Y _ _ f hf
    apply (computes_rank_succ f).weaken
    simp only [pow_zero, zero_mul, zero_add] at *
    omega
  | succ n ih =>
    have step : StripStep (min R (2^(n+1)+1)) (min R (2^n+1)) (2 ^ h) := by
      intro X Y _ _ f hf
      apply (hs _ _ f (hf.trans (min_le_left _ _))).mono _ le_rfl
      rw [pow_succ] at hf
      omega
    have hb : (2:ℕ) ^ h * (min R (2^(n+1)+1) + 1) ≤ 2 ^ (h + height R) := by
      rw [pow_add _ h (height R)]
      exact Nat.mul_le_mul_left _ ((Nat.succ_le_succ (min_le_left _ _)).trans (lt_two_height R))
    rw [Nat.succ_mul, Nat.add_comm (n * _), add_assoc]
    exact step.compute (Nat.two_pow_pos _) hb ih

theorem HalfRule.compute (hs : HalfRule R h) :
    AllBelow R (height R * (h + height R) + 3) := by
  have hR := lt_two_height R
  simpa only [min_eq_left (show R ≤ 2 ^ height R + 1 by omega)] using hs.compute_aux (height R)

def PolyHalf : Prop :=
  ∃ A p : ℕ, ∀ R : ℕ, HalfRule R (A * height R ^ p)

private theorem poly_charge (A p H : ℕ) (h : 1 ≤ H) :
    H * (A * H ^ p + H) + 3 ≤ (A+4) * H ^ (p+2) := by
  have h1 : H ^ (p + 1) ≤ H ^ (p + 2) := Nat.pow_le_pow_right h (by omega)
  have h2 : H ^ 2 ≤ H ^ (p + 2) := Nat.pow_le_pow_right h (by omega)
  have h3 : 1 ≤ H ^ (p+2) := one_le_pow₀ h
  calc
    _ = A * H ^ (p+1) + H ^ 2 + 3 * 1 := by ring
    _ ≤ A * H ^ (p+2) + H ^ (p+2) + 3 * H ^ (p+2) :=
      Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left A h1) h2) (Nat.mul_le_mul_left 3 h3)
    _ = _ := by ring

theorem PolyHalf.claim (hs : PolyHalf) : Claim := by
  obtain ⟨A, p, hr⟩ := hs
  apply claim_iff_polyCost.mpr
  refine ⟨A + 4, p + 2, fun X Y _ _ f => ?_⟩
  exact ((hr _).compute _ _ f le_rfl).weaken (poly_charge A p _ (height_pos _))

end LogRank
