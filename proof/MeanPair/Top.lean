module

public import MatrixCertificates.MultiplicationDegree

/-! MEAN-PAIR. Fixed high rows, including polynomials before and after normalization. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial
noncomputable section

structure Top (n : ℕ) (p : ℝ[X]) : Prop where
  cap : p.natDegree ≤ n
  coeff : p.coeff n = 1

structure Centered (n : ℕ) (p : ℝ[X]) : Prop extends Top n p where
  center : p.coeff (n-1) = 0

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

lemma Top.degree (h : Top n p) : p.natDegree = n := by
  refine le_antisymm h.cap (le_of_not_gt ?_)
  intro hn
  have := coeff_eq_zero_of_natDegree_lt hn
  exact one_ne_zero (h.coeff.symm.trans this)

lemma Top.monic (h : Top n p) : p.Monic := by
  rw [Monic.def,←coeff_natDegree,h.degree,h.coeff]

lemma Top.of_monic (hp : p.Monic) (hd : p.natDegree = n) : Top n p :=
  ⟨hd.le,hd ▸ hp.coeff_natDegree⟩

lemma Top.mul (h : Top n p) (g : Top m q) : Top (n+m) (p*q) := by
  refine .of_monic (h.monic.mul g.monic) ?_
  rw [natDegree_mul h.monic.ne_zero g.monic.ne_zero,h.degree,g.degree]

lemma Top.square (h : Top n p) : Top (n+n) (p^2) := by
  rw [sq];exact h.mul h

lemma Top.next (h : Top n p) (hn : 0 < n) : p.nextCoeff = p.coeff (n-1) := by
  simp [nextCoeff,h.degree,hn.ne']

lemma Top.second (h : Top n p) (g : Top m q) (hn : 0 < n) (hm : 0 < m) :
    (p*q).coeff (n+m-1) = p.coeff (n-1) + q.coeff (m-1) := by
  rw [←(h.mul g).next (by omega),h.monic.nextCoeff_mul g.monic,h.next hn,g.next hm]

lemma Top.plus (h : Top n p) (g : q.natDegree < n) : Top n (p+q) := by
  refine ⟨(natDegree_add_le ..).trans (max_le h.cap g.le),?_⟩
  rw [coeff_add,h.coeff,coeff_eq_zero_of_natDegree_lt g,add_zero]

lemma Centered.plus (h : Centered n p) (g : q.natDegree < n-1) : Centered n (p+q) := by
  refine ⟨h.toTop.plus (by omega),?_⟩
  rw [coeff_add,h.center,coeff_eq_zero_of_natDegree_lt g,zero_add]

lemma Top.lower (h : Top n p) (he : (p-q).natDegree < n) : Top n q := by
  have hd : q.natDegree ≤ n := by
    have hh := (natDegree_sub_le p (p-q)).trans (max_le h.cap he.le)
    rwa [sub_sub_cancel] at hh
  have hz := coeff_eq_zero_of_natDegree_lt he
  rw [coeff_sub,sub_eq_zero,h.coeff] at hz
  exact ⟨hd,hz.symm⟩

lemma reduce_row (hp : p.natDegree ≤ n+1) (hc : p.coeff (n+1) = 0) : p.natDegree ≤ n := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  by_cases he : i = n+1
  · exact he.symm ▸ hc
  exact coeff_eq_zero_of_natDegree_lt (by omega)

lemma equal_rows (h : (p-q).natDegree < n) : p.coeff n = q.coeff n := by
  simpa only [coeff_sub,sub_eq_zero] using coeff_eq_zero_of_natDegree_lt h

end
end MultiplicationBudget.MeanPair
