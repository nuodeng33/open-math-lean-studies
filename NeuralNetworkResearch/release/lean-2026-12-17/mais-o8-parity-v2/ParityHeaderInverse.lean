import ParityHeaderEval
import ParityOppositeNeutralHeader
import Mathlib.FieldTheory.Finite.Basic
/-! Inverting the top congruence is a proof, not a filtered list taken on trust. -/
namespace MAIS.CoinLine.Parity.SingleTail.Neutral
set_option maxRecDepth 4096

set_option maxHeartbeats 1200000
variable {s : Bool} {p c n u j : ℕ}

theorem top2_nat (s : Bool) (p c n : ℕ) : top2 s p c n = (wt2 s p c n : ℤ) := by
  unfold top2 wt2
  push_cast
  rfl

theorem Candidate.pass (H : Candidate s p c n) : cheap s p c n = true := by
  have hd := H.hd
  rw [top2_nat] at hd
  have hd' : 308947∣wt2 s p c n := by exact_mod_cast hd
  have hb := H.hb
  unfold budget shape at hb
  rw [top2_nat] at hb
  have hg := H.hg
  unfold lower upper at hg
  unfold cheap
  simp only [Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq,Bool.or_eq_true]
  refine ⟨⟨⟨⟨⟨H.hc,H.hc'⟩,H.hne⟩,Nat.mod_eq_zero_of_dvd hd'⟩,?_⟩,?_⟩
  · have hx := sub_le_iff_le_add.mp hb
    rw [add_comm] at hx
    norm_num at hx
    exact_mod_cast hx
  · rcases le_or_gt 827 n with hn|hn
    · exact .inl hn
    right
    specialize hg hn
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte, max_lt_iff] at hg
      simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq]
      have he : 414*827+(n:ℤ)*c < 827*(p:ℤ)+415*c := by linarith only [hg.2]
      exact_mod_cast he
    · simp only [↓reduceIte,lt_min_iff] at hg
      simp only [↓reduceIte,decide_eq_true_eq]
      have he : 827*(p:ℤ)+(n:ℤ)*c+414*c < 414*827+827*(c:ℤ) := by linarith only [hg.2]
      exact_mod_cast he

theorem regular_inverse (hj : 1≤j) (hj' : j≤8) (hp : p≤827)
    (he : 2+1654*c+p*u=308947*j) :
    regPrice u j=p ∧ regCoin u j=c := by
  have hn : 308947*j%827≠2 := by interval_cases j <;> decide
  have hv : p*u%827≠0 := by omega
  have hp' : p<827 := by
    by_contra! h
    have h0 : p=827 := by omega
    simp [h0] at hv
  have hu : ¬ 827∣u := by
    intro h
    exact hv (Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right h p))
  have hprime : Nat.Prime 827 := by norm_num
  have hi : Nat.ModEq 827 (u*u^825) 1 := by
    rw [←pow_succ']
    exact Nat.ModEq.pow_card_sub_one_eq_one hprime ((hprime.coprime_iff_not_dvd.mpr hu).symm)
  have heq : Nat.ModEq 827 (308947*j-2) (p*u) := by unfold Nat.ModEq; omega
  have hp0 : regPrice u j=p := by
    unfold regPrice
    rw [Nat.mul_mod_mod]
    have h := heq.mul_right (u^825)
    rw [Nat.mul_assoc] at h
    have h' := h.trans (hi.mul_left p)
    rw [Nat.mul_one] at h'
    exact (show _ = p%827 from h').trans (Nat.mod_eq_of_lt hp')
  refine ⟨hp0,?_⟩
  unfold regCoin
  rw [hp0]
  omega

theorem special_inverse (hpu : p*u ≤ 2000000) (hc : c≤826)
    (he : (1361:ℤ)∣2+1654*(c:ℤ)+(p:ℤ)*u) : specialCoin u p=c := by
  obtain ⟨k,hk⟩ := he
  rw [←Nat.cast_mul] at hk
  unfold specialCoin
  omega

theorem Candidate.code (H : Candidate s p c n) :
    ∃j, j<slots n ∧ atCode s n j=(p,c) := by
  have hn := H.hn
  have hn' := H.hn'
  have hp := H.hp
  have hc := H.hc'
  have hu : stem s n≤1652 := by unfold stem;split <;> omega
  have hd := H.hd
  unfold top2 at hd
  by_cases h : n%227=0
  · refine ⟨p,by simp [slots,h];omega,?_⟩
    have d1361 : (1361:ℤ)∣308947 := ⟨227,by norm_num⟩
    have hprime : Prime (1361:ℤ) := Nat.prime_iff_prime_int.mp (by norm_num : Nat.Prime 1361)
    have hnd : ¬(1361:ℤ)∣(n:ℤ) := by intro e;obtain ⟨k,hk⟩ := e;omega
    have h₀ := (hprime.dvd_mul.mp (d1361.trans hd)).resolve_left hnd
    have hb : p*stem s n ≤ 2000000 :=
      (Nat.mul_le_mul hp hu).trans (by decide)
    simp only [atCode,h,↓reduceIte,special_inverse hb hc h₀]
  · have hr : ¬(227:ℤ)∣(n:ℤ) := by
      intro hn0
      exact h (Nat.mod_eq_zero_of_dvd (by exact_mod_cast hn0))
    obtain ⟨i,hi,hi',he⟩ := compact_regular_header hn hn' hu hp hc hr hd
    let j := i.toNat
    have hj : (j:ℤ)=i := by simp [j,show 0 ≤ i by omega]
    rw [←hj] at he
    have hn0 : 2+1654*c+p*stem s n=308947*j := by exact_mod_cast he
    obtain ⟨ha,hb⟩ := regular_inverse (by omega) (by omega) hp hn0
    refine ⟨j-1,by simp only [slots,h,↓reduceIte];omega,?_⟩
    simp only [atCode,h,↓reduceIte,show j-1+1=j by omega,ha,hb]

theorem Candidate.checked {f : Bool → ℕ → ℕ → ℕ → Bool} (H : Candidate s p c n)
    (hh : row f s n=true) : f s p c n=true := by
  obtain ⟨j,hj,he⟩ := H.code
  have e := List.all_eq_true.mp hh j ((Length827Grid.interval ..).mpr (by omega))
  simpa only [sweep,he,H.pass,↓reduceIte] using e

#print axioms Candidate.checked

end MAIS.CoinLine.Parity.SingleTail.Neutral
