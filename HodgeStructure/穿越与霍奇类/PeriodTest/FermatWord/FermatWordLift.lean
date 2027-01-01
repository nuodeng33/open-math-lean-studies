import FermatWordJump
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Nat.GCD.BigOperators

namespace FermatWord

variable {d : ℕ} [NeZero d]

theorem primitive_lift (s : ℕ) (hs : 0 < s) (b : ZMod d) (hb : Allowed d s b) :
    ∃ u : ℕ, Nat.Coprime u s ∧ (u : ZMod d) = b := by
  let S := s.primeFactors.filter (fun p => ¬ p ∣ b.val)
  let a := ∏ p ∈ S, p
  refine ⟨b.val + d*a, ?_, ?_⟩
  · by_contra hn
    obtain ⟨p,hp,hu,hps⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    by_cases hpb : p ∣ b.val
    · have hpa := (hp.dvd_mul.mp ((Nat.dvd_add_right hpb).mp hu)).resolve_left
        (fun hpd => hb p hp hps hpd hpb)
      refine (hp.coprime_iff_not_dvd.mp (show Nat.Coprime p a from ?_)) hpa
      apply Nat.coprime_prod_right_iff.mpr
      intro q hq
      apply hp.coprime_iff_not_dvd.mpr
      intro hpq
      have he := (Nat.prime_dvd_prime_iff_eq hp
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1)).mp hpq
      exact (Finset.mem_filter.mp hq).2 (he ▸ hpb)
    · have hm : p ∈ S := Finset.mem_filter.mpr ⟨hp.mem_primeFactors hps hs.ne',hpb⟩
      have hpa : p ∣ a := Finset.dvd_prod_of_mem (fun i => i) hm
      exact hpb ((Nat.dvd_add_left (dvd_mul_of_dvd_right hpa d)).mp hu)
  · simp


theorem test_lift (m s u : ℕ) (hs : 0 < s) (hu : Nat.Coprime u s) (a : ZMod d) :
    test m s a (u : ZMod d) ↔ m * u ≡ a.val * s [MOD d * s] := by
  have eqn (hsm : s ∣ m) : m / s * u * s = m * u := by
    rw [mul_right_comm, Nat.div_mul_cancel hsm]
  constructor
  · rintro ⟨hsm,h⟩
    have hr : m / s * u ≡ a.val [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, Nat.cast_mul, h]
    simpa only [eqn hsm] using hr.mul_right' s
  · intro h
    have hsm := hu.symm.dvd_of_dvd_mul_right ((h.dvd_iff (dvd_mul_left s d)).mpr
      (dvd_mul_left s a.val))
    rw [← eqn hsm] at h
    refine ⟨hsm, ?_⟩
    have hd := Nat.ModEq.mul_right_cancel' hs.ne' h
    rwa [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val] at hd

variable {A : Type} [AddCommGroup A] {I : Type} [Fintype I]

theorem jumps_in_level (f : ZMod d → A) (hf : Distributed f)
    (m : I → ℕ) (hm : ∀ i, 0 < m i) (a : I → ZMod d) (ha : ∀ i, a i ≠ 0)
    (c : I → ℤ)
    (hj : ∀ s u : ℕ, 0 < s → Nat.Coprime u s →
      (∑ i : I, if m i * u ≡ (a i).val * s [MOD d * s] then c i else 0) = 0) :
    (∑ i : I, c i • f (a i)) = 0 := by
  apply distributed_jumps f hf m hm a ha c
  intro s hs b hb
  obtain ⟨u,hu,rfl⟩ := primitive_lift s hs b hb
  simpa only [test_lift _ s u hs hu] using hj s u hs hu

end FermatWord
