import HermiteJets

open Polynomial

namespace AffineLift

noncomputable section

theorem Jets.lower {q s : ℕ} {f : ℤ[X]} (hf : Jets q f) (h : s ≤ q) : Jets s f :=
  ⟨dvd_trans (pow_dvd_pow X (Nat.succ_le_succ h)) hf.1,
   dvd_trans (pow_dvd_pow (X - 1) (Nat.succ_le_succ h)) hf.2⟩

theorem Jets.same_remainder {q : ℕ} {f g : ℤ[X]} (hf : Jets q f) (hg : Jets q g) :
    block (q+1) ∣ f - g := by
  apply (block_coprime _ _).mul_dvd (dvd_sub hf.1 hg.1)
  simpa only [sub_sub_sub_cancel_right] using dvd_sub hf.2 hg.2

theorem Jets.unique_short {q : ℕ} {f : ℤ[X]} (h : Jets q f)
    (hs : f.natDegree ≤ 2*q + 1) : f = hermite q := by
  by_contra hn
  have a := natDegree_le_of_dvd (h.same_remainder (hermite_jets q)) (sub_ne_zero.mpr hn)
  rw [block_degree] at a
  have b := natDegree_sub_le f (hermite q)
  rw [hermite_degree] at b
  omega

theorem Jets.idem_mod {q : ℕ} {f : ℤ[X]} (hf : Jets q f) :
    block (q+1) ∣ f*f - f := by
  rw [show f*f - f = f * (f-1) by ring]
  exact mul_dvd_mul hf.1 hf.2

theorem Jets.error_mod {q : ℕ} {f : ℤ[X]} (hf : Jets q f) :
    block (q+1) ∣ (X-f) ^ (q+1) := by
  have hx : Jets 0 X := by simp [Jets]
  have hd := hx.same_remainder (hf.lower (Nat.zero_le q))
  have hw := pow_dvd_pow_of_dvd hd (q+1)
  simpa [block, mul_pow] using hw

variable {A : Type*} [Ring A]

/-- Polynomial identities in one generator hold even in a noncommutative ring. -/
theorem kill {a : A} {q : ℕ} (ha : (a*(a-1))^(q+1) = 0)
    {p : ℤ[X]} (hp : block (q+1) ∣ p) : aeval a p = 0 := by
  obtain ⟨u, rfl⟩ := hp
  unfold block
  rw [← mul_pow, map_mul, map_pow, map_mul, map_sub, aeval_X, map_one, ha, zero_mul]

theorem Jets.idem {a : A} {q : ℕ} {f : ℤ[X]} (h : Jets q f)
    (ha : (a*(a-1))^(q+1) = 0) : IsIdempotentElem (aeval a f) := by
  have e := kill ha h.idem_mod
  rw [map_sub, map_mul] at e
  exact sub_eq_zero.mp e

theorem Jets.near {a : A} {q : ℕ} {f : ℤ[X]} (h : Jets q f)
    (ha : (a*(a-1))^(q+1) = 0) : (a - aeval a f) ^ (q+1) = 0 := by
  simpa only [map_pow, map_sub, aeval_X] using kill ha h.error_mod

theorem commutes (a : A) (p : ℤ[X]) : Commute a (aeval a p) := by
  have e : Commute (X : ℤ[X]) p := mul_comm _ _
  simpa using e.map (aeval a)

theorem Jets.coherent {a : A} {q s : ℕ} {f : ℤ[X]} (h : Jets s f) (hs : q ≤ s)
    (ha : (a*(a-1))^(q+1) = 0) : aeval a f = aeval a (hermite q) := by
  have e := kill ha ((h.lower hs).same_remainder (hermite_jets q))
  rwa [map_sub, sub_eq_zero] at e

end
end AffineLift
