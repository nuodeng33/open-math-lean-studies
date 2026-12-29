import PairsOrder

noncomputable section
namespace RootBudget
open Polynomial
variable {K : Type} [Field K]
variable {n m : ℕ} {a b c : K[X]}

theorem shortEquality (h : X^n ∣ a - (1+X)*c)
    (ha : a.natDegree ≤ m) (hc : c.natDegree ≤ m) (he : m+1 < n) :
    a = (1+X)*c := by
  by_contra hn
  have hi := natDegree_le_of_dvd h (sub_ne_zero.mpr hn)
  rw [natDegree_X_pow] at hi
  have hu := natDegree_sub_le a ((1+X)*c)
  have hd := natDegree_mul_le (p := 1+X) (q := c)
  rw [polyDegree] at hd
  omega

theorem bothLimit (h : Both n a b c)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (hc : c.natDegree ≤ m)
    (hn : 2 ≤ n) : n ≤ 2*m := by
  rcases le_or_gt n (m+1) with H|H
  · omega
  have he := shortEquality h.2.2 ha hc H
  have hne : c ≠ 0 := fun e => h.2.1.2.1 (by rw [e,eval_zero])
  have hdeg := degree_of_contact hne h.2.1.2.2
  rw [he,natDegree_mul oneX hne,polyDegree] at ha
  omega

theorem incompatible (hm : 0 < m)
    (ha : a.natDegree ≤ m) (hb : b.natDegree ≤ m) (hc : c.natDegree ≤ m) :
    ¬Both (2*m+1) a b c := by
  intro h
  have hh := bothLimit h ha hb hc (by omega)
  omega

theorem contact_down {q : ℕ} (h : Contact n a b) (hq : q ≤ n) : Contact q a b :=
  dvd_trans (pow_dvd_pow _ hq) h

theorem root_down {q : ℕ} (h : SameRoot n a b) (hq : q ≤ n) : SameRoot q a b :=
  ⟨h.1,h.2.1,contact_down h.2.2 hq⟩

theorem both_down {q : ℕ} (h : Both n a b c) (hq : q ≤ n) : Both q a b c :=
  ⟨root_down h.1 hq,root_down h.2.1 hq,dvd_trans (pow_dvd_pow _ hq) h.2.2⟩


end RootBudget
