import PrefixFiniteDP

open MultiplicationBudget
open Polynomial MultiplicationBudget.KhanBounds MultiplicationBudget.KhanSieve
open MultiplicationBudget.ReverseBounds MultiplicationBudget.BudgetAsymptotics.Circuit

set_option maxHeartbeats 1600000

namespace MF25.PrefixFreedom

def SquareGap (D : Finset ℕ) (a z : ℕ) : Prop :=
  ∀ q, Shape D q → a = q.y → q.x = 2*q.y → q.y+q.v < z →
    z = q.y+q.u ∨ z = 2*q.u

variable {K : Type} [Field K] {V : Space K} {p f g w : K[X]}
  {D : Finset ℕ} {q : Four} {j z n b : ℕ}

private lemma below_x (H : Shape D q) (hj : j ∈ D) (h : j < q.x) : j ≤ q.y := by
  by_contra! bad
  have := rank_lt bad hj
  have := rank_lt h H.x
  have := H.ry
  omega

private lemma below_u (H : Shape D q) (hj : j ∈ D) (h : j < q.u) : j ≤ q.v := by
  by_contra! bad
  have := rank_lt bad hj
  have := rank_lt h H.u
  have := H.ru
  have := H.rv
  omega

private lemma low_tail (piv : Pivots V D) (H : Shape D q) (hp : p ∈ V)
    (hlt : p.natDegree < q.u) : p.natDegree ≤ q.v := by
  by_cases h : p = 0
  · simp [h]
  exact below_u H (piv.mem hp h) hlt

/-- Above the order y+v, repeating a doubled leading pivot can only
produce y+u or 2u. The factorization keeps both lower factors in V. -/
theorem square_gap (hist : History b n V) (piv : Pivots V D)
    (hf : Clean V f) (hg : Clean V g) (hw : w ∈ V) (he : (f*g-w).natDegree = z)
    (ok : Choice D f.natDegree g.natDegree z) : SquareGap D f.natDegree z := by
  intro q H ha hx hz
  obtain ⟨hvu,huy,_⟩ := H.order
  by_cases hz0 : z = q.y+q.u
  · exact Or.inl hz0
  have hb : g.natDegree = q.y := by
    have hle := ok.ord
    by_contra hn
    have hgu := H.below ok.right (by omega)
    rcases ok.matchTop with hit|hit
    · have hgv := below_u H ok.right (by omega)
      omega
    · have := below_x H hit (by omega)
      have := ok.pos
      omega
  obtain ⟨F,hF,G,hG,mF,mG,dF,dG,old⟩ := high_witness hist piv H hx
  let R := f-F
  let S := g-F
  let A := (f-F)+(g-G)
  let d := w-F*G
  have hR : R ∈ V := V.sub_mem hf.mem hF
  have hS : S ∈ V := V.sub_mem hg.mem hF
  have hA : A ∈ V := V.add_mem hR (V.sub_mem hg.mem hG)
  have hd : d ∈ V := V.sub_mem hw old
  have rlow : R.natDegree ≤ q.u := low_diff piv H hf hF mF ha dF
  have slow : S.natDegree ≤ q.u := low_diff piv H hg hF mF hb dF
  have alow : A.natDegree ≤ q.u :=
    (natDegree_add_le ..).trans (max_le rlow (low_diff piv H hg hG mG hb dG))
  have rs : (R*S).natDegree ≤ R.natDegree+S.natDegree := natDegree_mul_le
  have fa : (F*A).natDegree ≤ F.natDegree+A.natDegree := natDegree_mul_le
  have rep : f*g-w = F*A+R*S-d := by dsimp [A,R,S,d];ring
  have zlt : z < q.x := by
    have := ok.le
    have hn : z ≠ q.x := fun e => ok.fresh (e.symm ▸ H.x)
    omega
  have dlow : d.natDegree ≤ q.y := by
    by_cases hd0 : d = 0
    · simp [hd0]
    apply below_x H (piv.mem hd hd0)
    have diff : d = F*A+R*S-(f*g-w) := by rw [rep];abel
    rw [diff]
    apply (natDegree_sub_le ..).trans_lt
    exact max_lt ((natDegree_add_le ..).trans_lt (max_lt (by omega) (by omega))) (by omega)
  rw [rep] at he
  rcases alow.eq_or_lt with eq|lt
  · left
    have hi : (F*A).natDegree = q.y+q.u := by
      rw [natDegree_mul mF.ne_zero (positive_degree (by omega : 0<A.natDegree)),dF,eq]
    have hsum : (F*A+R*S).natDegree = (F*A).natDegree :=
      natDegree_add_eq_left_of_natDegree_lt (by omega)
    have hhigh : d.natDegree < (F*A+R*S).natDegree := by omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hhigh,hsum] at he
    exact he.symm.trans hi
  · right
    have aLow := low_tail piv H hA lt
    have hi : q.y+q.v < (R*S).natDegree := by
      have hu := natDegree_sub_le (F*A+R*S) d
      have hv := natDegree_add_le (F*A) (R*S)
      omega
    have er : R.natDegree = q.u := by
      by_contra hn
      have := low_tail piv H hR (by omega)
      omega
    have es : S.natDegree = q.u := by
      by_contra hn
      have := low_tail piv H hS (by omega)
      omega
    have ee : (R*S).natDegree = 2*q.u := by
      rw [natDegree_mul (positive_degree (by omega : 0<R.natDegree))
        (positive_degree (by omega : 0<S.natDegree)),er,es,two_mul]
    have hsum : (F*A+R*S).natDegree = (R*S).natDegree :=
      natDegree_add_eq_right_of_natDegree_lt (by omega)
    have hhigh : d.natDegree < (F*A+R*S).natDegree := by omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hhigh,hsum] at he
    exact he.symm.trans ee

end MF25.PrefixFreedom
