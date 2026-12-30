import Mathlib.NumberTheory.LSeries.PrimesInAP

namespace LocalArity
noncomputable section
variable {p : ℕ}

theorem exact_prime (hp : p.Prime) {b : ℕ} (hb : 0 < b) (n : ℕ) :
    ∃ q : ℕ, 0 < q ∧ ¬p ∣ q ∧ n < q*p^b ∧ (2*(q*p^b)+1).Prime := by
  let t := p^b
  have ht : 0 < t := pow_pos hp.pos b

  have hc : (2*t+1).Coprime (2*t) := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left _)
  have hp' : (2*t+1).Coprime p :=
    hc.of_dvd_right ((dvd_pow_self p hb.ne').trans (dvd_mul_left _ _))
  have hn : (2*t)*p ≠ 0 := (mul_pos (by omega) hp.pos).ne'
  obtain ⟨l,hl,hpr,hq⟩ := Nat.forall_exists_prime_gt_and_modEq
    (2*n+2*t+1) hn (hc.mul_right hp')
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (show 2*t+1 ≤ l by omega)).mp hq.symm
  have e : 2*((1+p*u)*t)+1 = l := by
    have a : l = 2*t+1+(2*t)*p*u := by omega
    rw [a]
    ring
  refine ⟨1+p*u,by omega,?_,?_,?_⟩
  · intro hd
    exact hp.not_dvd_one ((Nat.dvd_add_left (dvd_mul_right p u)).mp hd)
  · change n < (1+p*u)*t
    omega
  · rw [show 2*((1+p*u)*p^b)+1 = l from e]
    exact hpr

end
end LocalArity
