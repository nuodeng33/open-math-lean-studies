import WordGuard

namespace WordOperator

variable {ι : Type*} [Fintype ι] (σ : ι → ι) {m c L : ℤ} {v : ℕ → ι → ℤ}

theorem last_vanish (hm : 0 < m) (hc : 0 < c) (n : ℕ)
    (hv : ∀ j ≤ n, ∀ i, |v j i| < c)
    (he : block σ m c v (n+1) = 0) : v (n+1) = 0 := by
  have h := descend σ hm hc n (guarded σ hm hc n hv) (d := 1)
    (by decide) 0 (by rw [he, one_smul, lift_zero])
  ext i
  have hi := h i
  simp only [Pi.zero_apply, one_mul, zero_sub, abs_neg] at hi
  change v (n+1) i = 0
  rw [abs_lt] at hi
  omega

theorem unique (hm : 0 < m) (hc : 0 < c) (n : ℕ)
    (hv : ∀ j ≤ n, ∀ i, |v j i| < c)
    (he : block σ m c v n = 0) : ∀ j ≤ n, v j = 0 := by
  induction n with
  | zero =>
    rw [block_zero] at he
    intro j hj
    rwa [show j = 0 by omega]
  | succ n ih =>
    have hprev : ∀ j ≤ n, ∀ i, |v j i| < c := fun j hj => hv j (by omega)
    have htop := last_vanish σ hm hc n hprev he
    rw [block_succ, htop, lift_zero, add_zero] at he
    have hbelow : block σ m c v n = 0 := by
      ext i
      have h := congrFun he i
      rw [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hm.ne'
    intro j hj
    rcases eq_or_lt_of_le hj with heq | hlt
    · exact heq.symm ▸ htop
    exact ih hprev hbelow j (by omega)

theorem diagonal (hm : 0 < m) (hL : 0 ≤ L) (hc : 2*L < c)
    (n : ℕ) (t : ℕ → ι → ℤ) (u : ι → ℤ)
    (ht : ∀ j ≤ n, ∀ i, |t j i| ≤ L) (hu : ∀ i, |u i| ≤ L) :
    block σ m c t n = block σ m c (fun _ => u) n ↔ ∀ j ≤ n, t j = u := by
  constructor
  · intro he
    have hb : ∀ j ≤ n, ∀ i, |(t j - u) i| < c := by
      intro j hj i
      rw [Pi.sub_apply]
      have ht' := ht j hj i
      have hu' := hu i
      rw [abs_le] at ht' hu'
      rw [abs_lt]
      omega
    have hz : block σ m c (fun j => t j - u) n = 0 := by
      unfold block at he ⊢
      simp only [lift_sub, smul_sub, Finset.sum_sub_distrib, he, sub_self]
    intro j hj
    exact sub_eq_zero.mp (unique σ hm (by omega) n hb hz j hj)
  · intro ht'
    unfold block
    apply Finset.sum_congr rfl
    intro j hj
    have := Finset.mem_range.mp hj
    rw [ht' j (by omega)]

theorem single (hm : 0 < m) (n : ℕ) (t : ℕ → ι → ℤ) (u : ι → ℤ)
    (ht : ∀ j ≤ n, ∀ i, |t j i| ≤ 1) (hu : ∀ i, |u i| ≤ 1) :
    block σ m 3 t n = block σ m 3 (fun _ => u) n ↔ ∀ j ≤ n, t j = u :=
  diagonal σ hm (by decide : (0:ℤ) ≤ 1) (by decide) n t u ht hu

end WordOperator
