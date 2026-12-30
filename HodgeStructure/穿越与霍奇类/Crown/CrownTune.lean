import CrestProper

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {p q n h : ℕ}

def peaks (h n : ℕ) : Finset ℕ :=
  h.divisors.filter fun j => j.Prime ∧ j ≠ 2 ∧ j^n ∣ h

theorem in_peaks (hh : 0 < h) (hn : 0 < n) (hp : p.Prime) (ho : p ≠ 2)
    (he : h = q*p^n) : p ∈ peaks h n := by
  have hd : p^n ∣ h := he ▸ dvd_mul_left _ _
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨(dvd_pow_self p hn.ne').trans hd,hh.ne'⟩,hp,ho,hd⟩

theorem separate_primes (hp : p.Prime) (hq : q.Prime) (he : p ≠ q) (a b : ℕ) :
    IsCoprime (stair p a) (stair q b) := by
  have hm : IsCoprime (p : ℤ[X]) (q : ℤ[X]) := by
    simpa using (((Nat.coprime_primes hp hq).mpr he).isCoprime.map (Int.castRingHom ℤ[X]))
  obtain ⟨x,y,hxy⟩ := hm
  exact Ideal.isCoprime_iff_exists.mpr ⟨_,(stair p a).mul_mem_left x (first _ _),
    _,(stair q b).mul_mem_left y (first _ _),hxy⟩

def tuned (h n : ℕ) (z : Fin (n+1) → ℤ[X]) :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q : ℕ, h = q*p^n →
    ∀ i, z i - powers (p:ℤ[X]) (X^q+1) n i ∈ (stair p q)^(n+1)

theorem tune (hh : 0 < h) (hn : 0 < n) : ∃ z, tuned h n z := by
  let I : (peaks h n) → Ideal ℤ[X] := fun p =>
    (stair p.val (h / p.val^n))^(n+1)
  have hc : Pairwise (Function.onFun IsCoprime I) := by
    intro u v huv
    exact (separate_primes (mem_filter.mp u.property).2.1 (mem_filter.mp v.property).2.1
      (fun e => huv (Subtype.ext e)) (h/u.val^n) (h/v.val^n)).pow
  have ht := fun i : Fin (n+1) => Ideal.exists_forall_sub_mem_ideal hc
    (fun p => powers (p.val:ℤ[X]) (X^(h / p.val^n)+1) n i)
  choose z hz using ht
  refine ⟨z,fun p hp ho q he i => ?_⟩
  have ha := hz i ⟨p,in_peaks hh hn hp ho he⟩
  simp only [I,Nat.div_eq_of_eq_mul_left (pow_pos hp.pos n) he] at ha
  exact ha

end
end LocalArity
