import CrestSplit

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h n p : ℕ} {F : Type*} [Field F] {x : F}

theorem root_int (f : ℤ[X] →+* F) (j : ℕ) :
    IsRoot (cyclotomic j F) (f X) ↔ f (cyclotomic j ℤ) = 0 := by
  have hc : f.comp C = Int.castRingHom F := Subsingleton.elim _ _
  rw [IsRoot.def,← map_cyclotomic_int,← eval₂_eq_eval_map,← hc,← hom_eval₂]
  simp

theorem order_zero [CharZero F] (hn : 0 < n) (hr : IsRoot (cyclotomic n F) x) :
    n = orderOf x := by
  let _ : NeZero n := ⟨hn.ne'⟩
  exact (isRoot_cyclotomic_iff.mp hr).eq_orderOf

theorem order_positive (hp : p.Prime) [CharP F p] (hn : 0 < n)
    (hr : IsRoot (cyclotomic n F) x) :
    n = p ^ n.factorization p * orderOf x := by
  let _ : Fact p.Prime := ⟨hp⟩
  have h := Nat.not_dvd_ordCompl hp hn.ne'
  let _ : NeZero ((n / p ^ n.factorization p : ℕ) : F) :=
    ⟨fun e => h ((CharP.cast_eq_zero_iff F p _).mp e)⟩
  have he := Nat.ordProj_mul_ordCompl_eq_self n p
  have hm := (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := n.factorization p)
    (m := n / p ^ n.factorization p) (p := p) (μ := x)).mp (by rw [he]; exact hr)
  rw [←hm.eq_orderOf,he]

theorem positive_order (hn : n ∈ signs h) : 0 < n :=
  Nat.pos_of_mem_divisors (mem_sdiff.mp hn).1

theorem two_exact (hh : 0 < h) (hn : n ∈ signs h) :
    n.factorization 2 = (2*h).factorization 2 := by
  have hd := (signs_iff hh).mp hn
  have he := (Nat.factorization_le_iff_dvd (positive_order hn).ne'
    (show 2*h ≠ 0 by omega)).mpr hd.1
  by_contra hne
  apply hd.2
  apply (Nat.factorization_le_iff_dvd (positive_order hn).ne' hh.ne').mp
  intro q
  have hq := he q
  rw [Nat.factorization_mul (by decide) hh.ne',add_apply,
    Nat.Prime.factorization Nat.prime_two] at hq
  by_cases hx : q = 2
  · subst q
    rw [Nat.factorization_mul (by decide) hh.ne',add_apply,
      Nat.Prime.factorization Nat.prime_two,Finsupp.single_eq_same] at hne
    rw [Finsupp.single_eq_same] at hq
    omega
  · simpa [Finsupp.single_eq_of_ne hx] using hq

end
end LocalArity
