import KSFinalMsQuadratic

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}
theorem strict_touch (d m l a : ℕ) (hl : l≤d)
    (h : a<m ∨ m+2<a) :
    tangent d m l a < 2*(a:ℚ)^2 + |(d:ℚ)*((a:ℚ)-m)-2*l| := by
  have h1 : (0:ℚ)≤l := by positivity
  have h2 : (l:ℚ)≤d := by exact_mod_cast hl
  unfold tangent
  rcases h with h | h
  · have ha : (a:ℚ)<m := by exact_mod_cast h
    have h3 := mul_nonneg (sub_nonneg.mpr h2) (sub_nonneg.mpr ha.le)
    have h4 := mul_pos (sub_pos.mpr ha) (show (0:ℚ)<(m:ℚ)+2-a by linarith)
    linarith [neg_le_abs ((d:ℚ)*((a:ℚ)-m)-2*l)]
  have ha : (m:ℚ)+2<a := by exact_mod_cast h
  have h3 := mul_nonneg h1 (sub_nonneg.mpr ha.le)
  have h4 := mul_pos (sub_pos.mpr ha) (show (0:ℚ)<(a:ℚ)-m by linarith)
  linarith [le_abs_self ((d:ℚ)*((a:ℚ)-m)-2*l)]

theorem strict_row (m l : ℕ) (hl : l≤Fintype.card I)
    (hn : n=Fintype.card I*m+2*l)
    (t : Index I n) (i : I) (hi : occurrences t i<m ∨ m+2<occurrences t i) :
    tangent (Fintype.card I) m l (occurrences t i) < ∑ j, pairTerm t i j := by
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
  linarith [strict_touch _ _ _ _ hl hi]


theorem optimal_iff (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I)
    (x : Tensors I n) (h : fixed u x) (ho : n%2=1)
    (m l : ℕ) (hm : m%2=1) (hl : l≤Fintype.card I) (hn : n=Fintype.card I*m+2*l) :
    cost u k x = floorTerm (Fintype.card I) m l * size x ↔ balanced m x := by
  refine ⟨?_,equal_cost u hu k x h m l hn⟩
  intro he t ht i
  by_contra hi
  have hx := support u (units u hu) x h ho
  have row (s : Index I n) (hs : x s≠0) (j : I) :
      tangent (Fintype.card I) m l (occurrences s j) ≤ ∑ a, pairTerm s j a :=
    row_bound m l hl hn s j (by have := hx s hs j;omega)
  have special : tangent (Fintype.card I) m l (occurrences t i) < ∑ a, pairTerm t i a :=
    strict_row m l hl hn t i (by have := hx t ht i;omega)
  have hh : 2*(floorTerm (Fintype.card I) m l+n)*size x<2*allMoves x := by
    refine lt_of_lt_of_le ?_ (aggregate x)
    rw [size,dot,Finset.mul_sum]
    apply Finset.sum_lt_sum
    · intro s _
      by_cases hz : x s=0
      · simp [hz]
      rw [← pow_two,← total_tangent m l hn s]
      exact mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun j _ => row s hz j)) (sq_nonneg _)
    refine ⟨t,Finset.mem_univ _,?_⟩
    rw [← pow_two,← total_tangent m l hn t]
    exact mul_lt_mul_of_pos_right
      (Finset.sum_lt_sum (fun j _ => row t ht j) ⟨i,Finset.mem_univ _,special⟩)
      (sq_pos_of_ne_zero ht)
  rw [cost_identity u hu k x h] at he
  linarith

end Mass
end
end KSFinal
