module

public import Variations.PairStep

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

def rise : ℕ → ℕ
  | 0 => 0
  | n+1 => grow (rise n)

variable {K : Type} [Field K] [CharZero K] {A : Finset ℕ}
  {n t k M L N b r s u : ℕ} {P : Route K} {X : Space K}

omit [CharZero K] in
theorem Robust.long (h : Robust r N X t) : Long r X t :=
  h X le_rfl (Nat.le_add_right ..)

namespace Route

theorem Ready.ladder (ready : P.Ready n N L A)
    (h : P.Valid b n) (hk : k ≤ n) (pn : 0 < N)
    (lim : Limited r N (P.V k)) (robust : Robust r N X (rise u))
    (hx : X ≤ low K M) (gap : M+2*r < L) (old : ∀ i ∈ A, X ≤ P.V i)
    (cut : ∀ i ∈ A, i < k) (sub : X ≤ P.V k) (size : t*(18*N) ≤ A.card) :
    rise (u+t) ≤ N := by
  induction t generalizing A L X u M with
  | zero => exact lim _ (robust.long.mono sub)
  | succ t ih =>
    rw [Nat.succ_mul] at size
    obtain ⟨J,m,l,Y,inc,count,more,ysub,low,newgap,early,strong⟩ :=
      ready.two_blocks h hk pn lim robust hx gap old cut sub (by omega)
    rw [show u+(t+1) = u+1+t by omega]
    exact ih more strong low newgap early (fun _ hi => cut _ (inc hi)) ysub (by omega)

theorem Ready.limit (ready : P.Ready n N 1 A)
    (h : P.Valid b n) (hk : k ≤ n) (pn : 0 < N)
    (lim : Limited r N (P.V k)) (cut : ∀ i ∈ A, i < k)
    (init : 2*r < 2^s) (stop : N < rise t) : A.card < s*N+t*(18*N) := by
  by_contra! large
  obtain ⟨B,sub,count,more⟩ := ready.amplify h (by decide) (show s*N ≤ A.card by omega)
  rw [mul_one] at more
  have start : Robust r N (⊥ : Space K) (rise 0) := fun W _ _ => zero_long r W
  have gap : 0+2*r < 2^s := by omega
  have he := more.ladder h hk pn lim start bot_le gap (fun _ _ => bot_le)
    (fun _ hi => cut _ (sub hi)) bot_le (show t*(18*N) ≤ B.card by omega)
  rw [Nat.zero_add] at he
  omega

end Route

end
end MultiplicationBudget.Variations
