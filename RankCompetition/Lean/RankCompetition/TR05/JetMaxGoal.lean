module

public import RankCompetition.TR05.JetMaxMargin

/-!
Uniform bounds on the gap to the dimension limit. A shortfall in the
placement test can occur only strictly inside the final incomplete group.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RankCompetition.TR05.Jet.MaxAxis

variable {N h M r T : ℕ}

theorem row_mul (hN : 0 < N) (hh : 0 < h) (hl : (T-1)*N < r)
    (hr : r ≤ T*N) (ha : r*(N+h) ≤ N*M)
    (hbad : M < r + T*(h-1)) :
    0 < T*N-r ∧ T < h ∧ (M-r)*N < T*N*(h-1) ∧
    N*M + r < r*(N+h)+(N-1)*(h-1) ∧ M < (h-1)*(N+(h-1)) := by
  have ht : 0 < T := by by_contra! hg;rw [show T=0 by omega,zero_mul] at hr;omega
  have he : (T-1)*N + N = T*N := by rw [← Nat.succ_mul,show (T-1).succ=T by omega]
  have hx : T*(h-1)+T=T*h := by rw [← Nat.mul_succ,show (h-1).succ=h by omega]
  have hm : r ≤ M := by
    apply Nat.le_of_mul_le_mul_left _ hN
    rw [mul_comm]
    exact (Nat.mul_le_mul_left r (by omega : N ≤ N+h)).trans ha
  have h₁ : (M-r)*N < T*N*(h-1) := by
    rw [mul_right_comm T]
    apply Nat.mul_lt_mul_of_pos_right _ hN
    omega
  have h₂ : M*N < r*N+T*N*(h-1) := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right hbad hN]
  have h₃ : (T-1)*N*h < T*N*(h-1) := by
    nlinarith only [Nat.mul_lt_mul_of_pos_right hl hh,h₂,ha]
  have h₄ : T < h := by
    apply Nat.lt_of_mul_lt_mul_right (a:=N)
    nlinarith only [h₃,congrArg (fun w => w*h) he,congrArg (fun w => w*N) hx]
  have h₆ : 0 < T*N-r := by
    by_contra! ht'
    have : T*N = r := by omega
    nlinarith only [h₂,ha,congrArg (fun w => w*h) this,congrArg (fun w => w*N) hx]
  refine ⟨h₆,h₄,h₁,?_,?_⟩
  · have hp := Nat.mul_le_mul_right (h-1) (show T*N ≤ r+(N-1) by omega)
    have hh' : r*(h-1)+r=r*h := by rw [← Nat.mul_succ,show (h-1).succ=h by omega]
    nlinarith only [hp,h₂,hh']
  apply hbad.trans_le
  calc
    _ ≤ T*N+T*(h-1) := Nat.add_le_add_right hr _
    _ = T*(N+(h-1)) := (Nat.mul_add ..).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega : T ≤ h-1)

end RankCompetition.TR05.Jet.MaxAxis
