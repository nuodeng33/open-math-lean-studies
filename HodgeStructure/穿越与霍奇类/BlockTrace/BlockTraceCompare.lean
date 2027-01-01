import BlockTraceSeries

noncomputable section
namespace BlockTrace

open Polynomial

variable {K R : Type*} [Field K] [CommRing R]

def testpol (f : K →+* R) (q : ℕ → K) (n : ℕ) (x : R) :=
  ∑ i ∈ Finset.range n, f (q i) * x^i

def phase (x : R) := x*(2+x)

theorem compute_approx (f : K →+* R) (q : ℕ → K) (n : ℕ) (v : R) :
    eval₂RingHom f v (approx q n) = testpol f q n (phase v) := by
  have h : eval₂RingHom f v X = v := eval₂_X ..
  unfold approx coord testpol phase
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have k : eval₂RingHom f v (C (q i)) = f (q i) := eval₂_C ..
  rw [map_mul,k,map_pow,map_mul,map_add,map_ofNat,h]

theorem universal [CharZero K] (b : ℕ) (f : K →+* R) :
    ∃ q : ℕ → K, ∀ v : R, ∃ d : R,
      (2+v)^b=(1+v)*testpol f q b (phase v)+v^b*d := by
  obtain ⟨q,t,h⟩ := expansion ((2+(X:K[X]))^b) b
  refine ⟨q,fun v => ⟨eval₂RingHom f v t,?_⟩⟩
  have e := congrArg (eval₂RingHom f v) h
  have k : eval₂RingHom f v X = v := eval₂_X ..
  rwa [map_pow,map_add,map_ofNat,k,map_add,map_mul,map_add,map_one,k,
    compute_approx,map_mul,map_pow,k] at e

theorem phase_eq (w S : R) (b : ℕ) :
    power 2 b w S ^ 2 - w^(2*b) = w^(2*b) * phase (w*S) := by
  rw [power,phase,mul_pow,show (2-2)*b+1 = 1 by simp,pow_one,
    ← pow_mul,Nat.mul_comm b 2]
  ring

end BlockTrace
