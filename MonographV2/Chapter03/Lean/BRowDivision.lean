import AffineB.Centered
open Polynomial
namespace MultiplicationBudget.BRowBridge
open OrderedB
noncomputable section
variable {R : Type} [CommRing R] [Nontrivial R]

lemma degree_lt_of_bound {p q : R[X]} {d n : ℕ}
    (hp : p.natDegree ≤ d) (hq : q.Monic) (hqn : q.natDegree = n) (hd : d < n) :
    p.degree < q.degree := by
  apply lt_of_le_of_lt degree_le_natDegree
  rw [degree_eq_natDegree hq.ne_zero,hqn]
  exact_mod_cast hp.trans_lt hd

lemma rem_bound {p q : R[X]} {n : ℕ} (hq : q.Monic) (hqn : q.natDegree = n) (hn : 0<n) :
    (p %ₘ q).natDegree < n := by
  by_cases hp : p %ₘ q = 0
  · simpa [hp] using hn
  have h := degree_modByMonic_lt p hq
  rw [degree_eq_natDegree hp,degree_eq_natDegree hq.ne_zero,hqn] at h
  exact_mod_cast h

lemma div_centered {p q : R[X]} {m n : ℕ} (hp : Centered p m) (hq : Centered q n)
    (hmn : n < m) (hn : 0<n) : Centered (p /ₘ q) (m-n) := by
  have hd : (p /ₘ q).natDegree = m-n := by rw [natDegree_divByMonic _ hq.monic,hp.degree,hq.degree]
  have hm : (p /ₘ q).Monic := by
    change (p /ₘ q).leadingCoeff = 1
    rw [leadingCoeff_divByMonic_of_monic hq.monic (degree_lt_degree (hq.degree.symm ▸ hp.degree.symm ▸ hmn)).le]
    exact hp.monic
  refine ⟨hm,hd,?_⟩
  have hmul := hq.monic.nextCoeff_mul hm
  have he : Centered (q * (p /ₘ q)) m := by
    refine ⟨hq.monic.mul hm,?_,?_⟩
    · rw [hq.monic.natDegree_mul hm,hq.degree,hd]; omega
    · have hdecomp := modByMonic_add_div p q
      have hrem := rem_bound (p:=p) hq.monic hq.degree hn
      have hde : (q * (p /ₘ q)).natDegree = m := by
        rw [hq.monic.natDegree_mul hm,hq.degree,hd]; omega
      rw [nextCoeff_of_natDegree_pos (by omega : 0<(q*(p /ₘ q)).natDegree),hde]
      have h := congrArg (fun v : R[X] => v.coeff (m-1)) hdecomp
      rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (p %ₘ q).natDegree < m-1),zero_add,hp.prev (by omega)] at h
      exact h
  rw [he.zero,hq.zero,zero_add] at hmul
  exact hmul.symm

omit [Nontrivial R] in
lemma high_coeff_mul {p q : R[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.natDegree ≤ n) :
    (p*q).coeff (m+n) = p.coeff m * q.coeff n :=
  coeff_mul_add_eq_of_natDegree_le hp hq

end
end MultiplicationBudget.BRowBridge
