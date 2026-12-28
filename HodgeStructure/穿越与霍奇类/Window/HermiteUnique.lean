import HermiteEval

open Polynomial

namespace AffineLift

noncomputable section

variable {A : Type*} [Ring A]

theorem restrict_pow {x y z : A} (h : Commute x y) (e : x*z = y*z) (j : ℕ) :
    x^j * z = y^j * z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, mul_assoc, e, ← mul_assoc, (h.pow_left j).eq,
      mul_assoc, ih, ← mul_assoc, ← pow_succ']

theorem Jets.fixes {q : ℕ} {f : ℤ[X]} (hf : Jets q f)
    {a p : A} (hc : Commute a p) (he : IsIdempotentElem p) (hn : (a-p)^(q+1)=0) :
    aeval a f = p := by
  have c : Commute (a-p) a := (Commute.refl a).sub_left hc.symm
  have z : a^(q+1) * (1-p) = 0 := by
    have w : (a-p)*(1-p) = a*(1-p) := by rw [sub_mul, mul_sub p, mul_one, he.eq, sub_self, sub_zero]
    rw [← restrict_pow c w, hn, zero_mul]
  have o : (a-1)^(q+1) * p = 0 := by
    have w : (a-p)*p = (a-1)*p := by rw [sub_mul, he.eq, sub_mul, one_mul]
    rw [← restrict_pow (c.sub_right (Commute.one_right _)) w, hn, zero_mul]
  have h₀ : aeval a f * (1-p) = 0 := by
    obtain ⟨g,e⟩ := hf.1
    rw [e, mul_comm, map_mul, map_pow, aeval_X, mul_assoc, z, mul_zero]
  have h₁ : (aeval a f - 1) * p = 0 := by
    obtain ⟨g,e⟩ := hf.2
    rw [← map_one (aeval (R := ℤ) a), ← map_sub, e, mul_comm, map_mul, map_pow, map_sub,
      aeval_X, map_one, mul_assoc, o, mul_zero]
  rw [mul_sub, mul_one, sub_eq_zero] at h₀
  rw [sub_mul, one_mul, sub_eq_zero] at h₁
  exact h₀.trans h₁

/-- All commuting idempotents equal to a fixed input modulo nilpotents agree. -/
theorem unique_correction {a p : A} {q : ℕ} (ha : (a*(a-1))^(q+1)=0)
    (hc : Commute a p) (he : IsIdempotentElem p) (hn : IsNilpotent (a-p)) :
    p = aeval a (hermite q) := by
  obtain ⟨j,hj⟩ := hn
  let s := q+j
  have hq : q ≤ s := Nat.le_add_right _ _
  have hs : j ≤ s+1 := by omega
  exact ((hermite_jets s).fixes hc he (pow_eq_zero_of_le hs hj)).symm.trans
    ((hermite_jets s).coherent hq ha)

theorem existence_unique {a : A} {q : ℕ} (ha : (a*(a-1))^(q+1)=0) :
    ∃! p, Commute a p ∧ IsIdempotentElem p ∧ IsNilpotent (a-p) := by
  refine ⟨aeval a (hermite q), ⟨commutes _ _, (hermite_jets q).idem ha,
      q+1, (hermite_jets q).near ha⟩, ?_⟩
  rintro p ⟨h₁,h₂,h₃⟩
  exact unique_correction ha h₁ h₂ h₃

end
end AffineLift
