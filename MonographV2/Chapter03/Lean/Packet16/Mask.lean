module
public import BReflection.WordAction

/-! A table with every exponent at most fifteen satisfies the
sixteen-exponent input guard in the monomial routing lemma. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.Packet.Short
set_option maxHeartbeats 500000

def exponentMask : ℕ → ℕ
  | 0 => 0
  | n+1 => 15+32*exponentMask n

theorem fits {x u : ℕ} (n : ℕ) (h : x &&& (u*exponentMask n) = x)
    (hu : u ≤ 1) : mkeyExpsLe n 16 x = true := by
  induction n generalizing x with
  | zero =>
    rw [exponentMask,mul_zero,Nat.and_zero] at h
    rw [←h]
    rfl
  | succ n ih =>
    have h₀ := congrArg (fun a : ℕ => a % 2^5) h
    have h₁ := congrArg (fun a : ℕ => a / 2^5) h
    rw [Nat.and_mod_two_pow,show 2^5=32 by decide,exponentMask] at h₀
    rw [Nat.and_div_two_pow,show 2^5=32 by decide,exponentMask] at h₁
    have he : u*(15+32*exponentMask n)%32 = 15*u := by
      rw [mul_add,mul_left_comm u 32]
      omega
    have hd : u*(15+32*exponentMask n)/32 = u*exponentMask n := by
      rw [mul_add,mul_left_comm u 32]
      omega
    rw [he] at h₀
    rw [hd] at h₁
    have hl : x%32 ≤ 15*u := h₀ ▸ Nat.and_le_right
    rw [mkeyExpsLe,ih h₁,Bool.and_true,Nat.ble_eq]
    omega

theorem fast_ready (s : Scheme) (mark : ℕ)
    (h : mark+B^s.dim=B*mark+1)
    (hc : s.data &&& (keyMax*mark)=s.data)
    (hm : exponentMask s.n < B)
    (he : s.data &&& (exponentMask s.n*mark) = s.data) : Ready s mark := by
  have hu := bound_repeated 1 (by decide) s.dim mark (by simpa only [one_mul] using h)
  have hb : Bound (keyMax*mark) keyMax := by
    simpa only [Nat.add_zero,Nat.mul_one] using bound_muladd keyMax hu (bound_zero 0) (by decide)
  refine ⟨hu,bound_mask hb hc,?_⟩
  intro i _
  have hd := congrArg (fun x => digit x i) he
  have hp := digit_lin (exponentMask s.n) hu (bound_zero 0)
    (by simpa only [Nat.mul_one,Nat.add_zero] using hm) i
  simp only [Nat.add_zero,digit_nil] at hp
  rw [digit_and,hp,mul_comm] at hd
  rw [key_digit]
  exact fits _ hd (hu i)

#print axioms fits
#print axioms fast_ready
end MultiplicationBudget.BReflection.TransferWide.Packet.Short
