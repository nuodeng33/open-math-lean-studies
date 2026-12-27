module

public import LogRank.SymmetricPower

/-!
For any fixed exponent t/(t+1), it suffices to test symmetric
tables with a uniform exponential-in-log-power saving on each
normalized product increment starting at degree one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Dilute

open Finset

def Test (t : ℕ) : Prop :=
  ∃ A p : ℕ, ∀ (I : Type) [Fintype I] [Nonempty I] (g : I → I → Bool),
    let s := (bitMatrix g).rank
    3 ≤ s → Function.swap g = g →
    (∃ k : ℕ, height s ^ t ≤ k ^ (t+1) ∧ Universal g (2^k) s) →
      ∃ F : Finset I, Fintype.card I ≤ 2^(A*height s^p)*F.card ∧ Thin g ((s+1)/2) F

theorem test_of_claim (t : ℕ) (hc : Claim) : Test t := by
  obtain ⟨A,p,h⟩ := claim_iff_real_menu.mp hc
  refine ⟨A,p,fun I _ _ g _ he _ => ?_⟩
  have hl := (realMenuMin_zero_iff g _ (Nat.two_pow_pos _)).mp (h I I g)
  rw [StripLibrary,he,or_self] at hl
  obtain ⟨U,hu,hb⟩ := hl.big univ_nonempty
  rw [card_univ] at hb
  exact ⟨U,hb,hu⟩

def exponent (p t : ℕ) := (t+1)*p+t

def cost (A p t : ℕ) := 8*(A+2)*2^(exponent p t + exponent p t)

theorem cost_bound (A p t H : ℕ) (hp : 1 ≤ H) :
    let n := (2*H)^t
    let b := A*(2*n*H)^p
    2*(4*n)*(b+n+1) ≤ cost A p t * H^(exponent p t + exponent p t) := by
  let a := 2*H
  let N := a ^ exponent p t
  have ha : 1 ≤ a := by unfold a; omega
  have h₁ : a^t ≤ N := Nat.pow_le_pow_right ha (by unfold exponent; omega)
  have h₂ : (2*a^t*H)^p ≤ N := by
    rw [show 2*a^t*H = a^(t+1) by rw [pow_succ]; unfold a; ring,← pow_mul]
    exact Nat.pow_le_pow_right ha (by unfold exponent; omega)
  have h₃ : 1 ≤ N := pow_pos (show 0 < a from ha) (exponent p t)
  have hb : A*(2*a^t*H)^p+a^t+1 ≤ (A+2)*N := by
    rw [Nat.add_mul]
    have := Nat.mul_le_mul_left A h₂
    omega
  apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left 4 h₁)) hb).trans
  apply le_of_eq
  unfold cost N a
  rw [mul_pow, pow_add 2, pow_add H]
  ring

theorem Test.claim {t : ℕ} (htest : Test t) : Claim := by
  obtain ⟨A,p,h⟩ := htest
  apply (claim_iff_stable 0).mpr
  refine ⟨cost A p t,exponent p t + exponent p t,
    fun R X Y _ _ f hf hs => ?_⟩
  let _ := hs.left
  let _ := hs.right
  by_contra! hr
  let H := height R
  let n := (2*H)^t
  let b := A*(2*n*H)^p
  have hh : 1 ≤ H := height_pos _
  have hn : 0 < n := pow_pos (Nat.mul_pos (by decide) hh) _
  have ha : 2*(4*n)*(b+n+1) ≤ cost A p t * H^(exponent p t + exponent p t) :=
    cost_bound A p t H hh
  have hr' : 3 ≤ (bitMatrix f).rank := by
    by_contra! he
    have h₁ := (Nat.le_mul_of_pos_right (2*(4*n)) (Nat.succ_pos (b+n))).trans ha
    exact hr.not_ge (Sparse.low_rank hs (by change _ < cost A p t * H^_; omega))
  have hx : Keeps f (2*(4*n)) 1 (b+n) := keeps_of_stable hs hr (by omega) ha
  have hy : Keeps (Function.swap f) (2*(4*n)) 1 (b+n) :=
    keeps_of_stable hs.swap (by rwa [swap_rank]) (by omega) ha
  obtain ⟨I,_,_,g,he,hg,hk,hb⟩ := many_mirrors hr' hn hx hy
  let s := (bitMatrix g).rank
  have hs' : 3 ≤ s := by
    rw [show s = _ from hg]
    exact hr'.trans (by simpa only [pow_one] using
      Nat.pow_le_pow_right (show 0 < (bitMatrix f).rank by omega) (by omega : 1 ≤ 2*n))
  have hu : height s ≤ 2*n*H := by
    rw [show s = _ from hg]
    exact (height_power (by omega) (by omega)).trans
      (Nat.mul_le_mul_left _ (height_mono hf))
  have ht : height s^t ≤ n^(t+1) := by
    apply (Nat.pow_le_pow_left hu t).trans
    rw [show 2*n*H=n*(2*H) by ring, mul_pow,pow_succ]
  obtain ⟨F,hf',hthin⟩ := h I g hs' he ⟨n,ht,hb⟩
  have hm : Fintype.card I ≤ 2^b*F.card :=
    hf'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left hu p))))
  have hz := hk F hm
  rw [← Nat.mul_assoc] at hz
  exact half_impossible hs' hn hz hthin

theorem claim_iff_test (t : ℕ) : Claim ↔ Test t :=
  ⟨test_of_claim t,Test.claim⟩

end LogRank.Dilute
