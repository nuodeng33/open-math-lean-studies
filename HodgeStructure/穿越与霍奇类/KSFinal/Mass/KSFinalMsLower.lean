import KSFinalMsPairBound

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

def floorTerm (d m l : ℕ) : ℚ :=
  (d:ℚ)*m*((m:ℚ)-1)+(4*(m:ℚ)+2)*l+2*l*((d:ℚ)-l)

def tangent (d m l : ℕ) (p : ℚ) : ℚ :=
  2*((2*m+2)*p-m*((m:ℚ)+2))+((d:ℚ)-2*l)*(p-m)+2*l

theorem touch (d m l a : ℕ) (hl : l≤d)
    (h : a≤m ∨ m+2≤a) :
    tangent d m l a ≤ 2*(a:ℚ)^2 + |(d:ℚ)*((a:ℚ)-m)-2*l| := by
  have h1 : (0:ℚ)≤l := by positivity
  have h2 : (l:ℚ)≤d := by exact_mod_cast hl
  unfold tangent
  rcases h with h | h
  · have ha : (a:ℚ)≤m := by exact_mod_cast h
    have h3 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ha)
    have h4 := mul_nonneg (sub_nonneg.mpr ha) (show (0:ℚ)≤(m:ℚ)+2-a by linarith)
    linarith [neg_le_abs ((d:ℚ)*((a:ℚ)-m)-2*l)]
  have ha : (m:ℚ)+2≤a := by exact_mod_cast h
  have h3 := mul_nonneg h1 (sub_nonneg.mpr ha)
  have h4 := mul_nonneg (sub_nonneg.mpr ha) (show (0:ℚ)≤(a:ℚ)-m by linarith)
  linarith [le_abs_self ((d:ℚ)*((a:ℚ)-m)-2*l)]

theorem row_bound (m l : ℕ) (hl : l≤Fintype.card I)
    (hn : n=Fintype.card I*m+2*l)
    (t : Index I n) (i : I) (hi : occurrences t i≤m ∨ m+2≤occurrences t i) :
    tangent (Fintype.card I) m l (occurrences t i) ≤ ∑ j, pairTerm t i j := by
  have he : ∑ j, ((occurrences t j:ℚ) - (occurrences t i:ℚ)) =
      -((Fintype.card I:ℚ)*((occurrences t i:ℚ)-m)-2*l) := by
    rw [Finset.sum_sub_distrib,occ_sumQ,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hn' : (n:ℚ)=(Fintype.card I:ℚ)*m+2*l := by exact_mod_cast hn
    rw [hn']
    ring
  have hh := Finset.abs_sum_le_sum_abs (fun j =>
    (occurrences t j:ℚ) - (occurrences t i:ℚ)) Finset.univ
  rw [he,abs_neg] at hh
  simp only [pairTerm,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  linarith [touch _ _ _ _ hl hi]

theorem total_tangent (m l : ℕ) (hn : n=Fintype.card I*m+2*l)
    (t : Index I n) :
    ∑ i, tangent (Fintype.card I) m l (occurrences t i) =
      2*(floorTerm (Fintype.card I) m l + n) := by
  simp only [tangent,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,occ_sumQ]
  have hn' : (n:ℚ)=(Fintype.card I:ℚ)*m+2*l := by exact_mod_cast hn
  rw [hn',floorTerm]
  ring

end Mass
end
end KSFinal
