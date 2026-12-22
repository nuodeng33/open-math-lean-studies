module

public import ReverseBounds.History

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section


open Filter SecondTerm AlgebraicBoundary

/-- A third-order upper bound for any fixed multiple of the square budget
as a raw product cap. The normalized excess uses the actual output degree. -/
theorem cap_signal {B : ℕ} (hb : 0 < B) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ b r : ℕ, b ≤ m^2*B → IndependentPoint b m r →
      (r:ℝ) < (m:ℝ)^2 ∧ signal m r ≤ 7/2+level B+δ := by
  have dp : 0 < δ/2 := by positivity
  filter_upwards [large_eventually,small_overhead dp,signal_upper (7/2+level B+δ/2) dp]
    with m hm hs hu
  intro b r he hp
  obtain ⟨n,hn,D,c,led,pay⟩ := hp.ledger
  have ht := led.refined pay hn hm hb
  rw [led.count_cap he,sub_self,mul_zero,add_zero] at ht
  rw [show 7/2+level B+δ = 7/2+level B+δ/2+δ/2 by ring]
  exact hu _ (by linarith only [ht,hs])

theorem capped_signal {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, signal m (cappedD m) ≤ 7/2+δ := by
  filter_upwards [eventually_ge_atTop 3,cap_signal (by decide : 0 < 1) hd] with m hm h
  have le := (capped_order m).2.2.2.trans (FiveUpper.D_lt_square hm).le
  have hit : IndependentPoint (cappedD m) m (cappedD m) :=
    point_of_no_relation (cappedD_greatest m).1
  simpa only [show level 1 = 0 by simp [level],add_zero] using
    (h _ _ (by simpa using le) hit).2

lemma split_degrees {b n c : ℕ} {D : Finset ℕ} (h : Ledger b D n c)
    {M : ℕ} (hm : 1 ≤ M) : count M D + (D.filter fun j => M < j).card = n := by
  induction h with
  | start => simpa [count_start,Finset.filter_insert]
  | @step D n c a z old fresh _ _ ih =>
    rw [count_insert _ fresh (old.fresh fresh),Finset.filter_insert]
    rcases le_or_gt z M with le|lt
    · rw [ite_eq_left le,ite_eq_right le.not_gt]
      omega
    rw [ite_eq_right lt.not_ge,ite_eq_left lt,
      Finset.card_insert_of_notMem (by simp [fresh])]
    omega

/-- In the unrestricted problem, exceeding this threshold requires
more than A*m/log₂m actual pivot degrees above B*m². -/
theorem necessary_tail {B : ℕ} (hb : 0 < B) (A : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ m : ℕ in atTop, ∀ r : ℕ, NoIdentity m r →
      7/2+level B+2*A+δ < signal m r →
      ∃ (K : Type) (_ : Field K) (_ : CharZero K) (p : K[X]) (n : ℕ) (W : Space K)
          (D : Finset ℕ) (c : ℕ), n ≤ m ∧ History (2^m) n W ∧ p ∈ W ∧ p.natDegree = r ∧
        AlgebraicIndependent ℚ (fun j : Fin (r+1) => p.coeff j.val) ∧
        Pivots W D ∧ Ledger (2^m) D n c ∧ r+c ≤ n^2+4*n+1 ∧
        A*unitSize m < ((D.filter fun j => m^2*B < j).card:ℝ) := by
  have dp : 0 < δ/2 := by positivity
  filter_upwards [large_eventually,small_overhead dp,signal_upper (7/2+level B+2*A+δ/2) dp]
    with m hm hs hu
  intro r hr high
  obtain ⟨K,_,_,p,n,W,hn,hw,hp,hdg,hind⟩ := (point_of_noIdentity hr).history
  obtain ⟨D,c,hpiv,led,pay⟩ := hw.readout hp hind
  refine ⟨K,inferInstance,inferInstance,p,n,W,D,c,hn,hw,hp,hdg,hind,hpiv,led,pay,?_⟩
  have hp := hm.positive
  have he := split_degrees led (show 1 ≤ m^2*B by exact Nat.succ_le_of_lt (by positivity))
  have eq : (count (m^2*B) D:ℝ) + (D.filter fun j => m^2*B < j).card = n := by exact_mod_cast he
  rw [← sub_eq_of_eq_add' eq.symm]
  by_contra! low
  have bound := mul_le_mul_of_nonneg_left low (show 0 ≤ 2*unitSize m by linarith [hm.u_pos])
  rw [show 2*unitSize m*(A*unitSize m) = 2*A*scale m by rw [←square_unit];ring] at bound
  have h : (r:ℝ) ≤ (m:ℝ)^2 - expansion m + (7/2+level B+2*A+δ/2)*scale m := by
    linarith only [led.refined pay hn hm hb,bound,hs]
  linarith only [high,(hu _ h).2]

end
end MultiplicationBudget.ReverseBounds
