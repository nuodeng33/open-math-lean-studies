module

public import LogRank.JetRankValues

/-! An explicit sufficient threshold for the intrinsic rank condition at fixed polynomial growth. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {n r s k : ℕ}

theorem RankRoom.mono (h : RankRoom r n) (hs : s ≤ r) : RankRoom s n := by
  obtain ⟨hn,k,hk,hk',hc⟩ := h
  have hm : rankPrice s n ≤ rankPrice r n := by
    unfold rankPrice
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ s)
        (by exact_mod_cast hs : (s:ℝ) ≤ r) 2) (by norm_num)) (by positivity)
  exact ⟨hn,k,hk,hk',(pow_le_pow_left₀ (by unfold rankPrice; positivity) hm _).trans hc⟩

theorem rankRoom_of_power (hn : 8 ≤ n) (hr : r ≤ n^k)
    (hk : 2^(64*(k+3)) ≤ n) : RankRoom r n := by
  have hn' : 0 < n := by omega
  have he : (2:ℝ) ≤ n := by exact_mod_cast (by omega : 2 ≤ n)
  have hm : rankPrice r n ≤ (n:ℝ)^(2*k+5) := by
    have hu : (r:ℝ)^2 ≤ ((n:ℝ)^k)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hr) _
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul he hu (by positivity) (by positivity)) (by positivity : 0 ≤ (n:ℝ)^4)).trans_eq ?_
    rw [← pow_mul,← pow_succ',← pow_add,show k*2+1+4 = 2*k+5 by omega]
  refine ⟨hn,64*(k+3),by omega,hk,?_⟩
  apply (pow_le_pow_left₀ (by unfold rankPrice; positivity) hm 256).trans
  rw [← pow_mul]
  exact pow_le_pow_right₀ (by linarith only [he]) (by omega)

theorem rankRoom_quadratic (hn : 8 ≤ n) (hr : r ≤ n^k)
    (hk : 2^(64*(2*k+4)) ≤ n) : RankRoom (r^2+r) n := by
  have hn' : 0 < n := by omega
  have hh : r^2 + r ≤ n^(2*k+1) := by
    have h₁ := Nat.pow_le_pow_left hr 2
    rw [← pow_mul,Nat.mul_comm k 2] at h₁
    have h₂ := hr.trans (Nat.pow_le_pow_right hn' (show k ≤ 2*k by omega))
    rw [pow_succ]
    exact (Nat.add_le_add h₁ h₂).trans
      ((Nat.mul_two _).symm.le.trans (Nat.mul_le_mul_left _ (by omega)))
  exact rankRoom_of_power hn hh hk

end LogRank.Jet
