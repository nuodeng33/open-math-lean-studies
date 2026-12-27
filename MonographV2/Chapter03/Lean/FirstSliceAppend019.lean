module
public import BReflection.WordAction

/-! A certificate with extra monomial keys can reuse rows already certified
over the original list of generators. Only the unused suffix of a key table
may change, and each reused vector must end strictly before that suffix. -/

@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Grow
set_option maxHeartbeats 500000

def append (s : Scheme) (k extra : ℕ) : Scheme :=
  { s with data := s.data + B ^ k * extra }

theorem valid {s : Scheme} (h : Valid s) (k extra : ℕ) :
    Valid (append s k extra) := h

theorem lower_digit (x k extra i : ℕ) (h : i < k) :
    digit (x + B ^ k * extra) i = digit x i := by
  induction i generalizing k x with
  | zero =>
    cases k with
    | zero => omega
    | succ k =>
      rw [digit_zero, digit_zero, pow_succ', Nat.mul_assoc, Nat.add_mul_mod_self_left]
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [digit_succ, digit_succ, pow_succ', Nat.mul_assoc,
        Nat.add_mul_div_left _ _ (by decide : 0 < B)]
      exact ih _ _ (by omega)

theorem lower_key (s : Scheme) (k extra i : ℕ) (h : i < k) :
    (append s k extra).key i = s.key i := by
  rw [key_digit, key_digit]
  exact lower_digit _ _ _ _ h

theorem dot_eq {A : Type*} [CommRing A] (f g : ℕ → A) (z d k : ℕ)
    (hz : z < B ^ k) (h : ∀ i, i < k → f i = g i) : dot f z d = dot g z d := by
  induction k generalizing f g z d with
  | zero =>
    rw [pow_zero] at hz
    rw [show z = 0 by omega, dot_zero, dot_zero]
  | succ k ih =>
    cases d with
    | zero => rfl
    | succ d =>
      have lim : z / B < B ^ k := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mpr
        simpa only [pow_succ] using hz
      rw [dot, dot, h 0 (by omega)]
      rw [ih (fun i => f (i+1)) (fun i => g (i+1)) _ _ lim
        (fun i hi => h (i+1) (by omega))]

theorem good {s : Scheme} {z : ℕ} (k extra : ℕ)
    (h : Good s z) (hz : z < B ^ k) : Good (append s k extra) z := by
  refine ⟨h.1, ?_⟩
  intro A _ hp x ho
  have hh : ∀ i, i < k → (append s k extra).basis x i = s.basis x i := by
    intro i hi
    unfold Scheme.basis
    rw [lower_key _ _ _ _ hi]
    rfl
  exact (dot_eq _ _ _ _ _ hz hh).trans (h.2 hp x ho)

#print axioms lower_digit
#print axioms lower_key
#print axioms dot_eq
#print axioms good
end MultiplicationBudget.BReflection.TransferWide.Packet.Grow
