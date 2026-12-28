module

public import KhanSieve.HighProduct

/-! A true doubled maximum forces the reduced degree no higher than the next two pivots. -/
@[expose] public section
namespace MultiplicationBudget.KhanSieve
open Polynomial BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

variable {D : Finset ℕ} {a b z x y u v r k n e m h t : ℕ}
variable {q : Four}

variable {K : Type} [Field K] {V W : Space K} {p w f g F G : K[X]}

lemma monic_difference (hf : f.Monic) (hg : g.Monic)
    (he : f.natDegree = a) (hd : g.natDegree = a) (ha : 0 < a) : (f-g).natDegree < a := by
  have hu := natDegree_sub_le f g
  have hc : (f-g).coeff a = 0 := by
    have h₁ : f.coeff a = 1 := he ▸ hf.coeff_natDegree
    have h₂ : g.coeff a = 1 := hd ▸ hg.coeff_natDegree
    rw [coeff_sub,h₁,h₂,sub_self]
  by_contra! hi
  have hx : (f-g).natDegree = a := by omega
  rw [← hx,coeff_natDegree] at hc
  exact leadingCoeff_ne_zero.mpr (positive_degree (show 0 < (f-g).natDegree by omega)) hc

lemma low_diff (piv : Pivots V D) (h : Shape D q)
    (hf : Clean V f) (hF : F ∈ V) (hm : F.Monic)
    (he : f.natDegree = q.y) (hd : F.natDegree = q.y) :
    (f-F).natDegree ≤ q.u := by
  by_cases hz : f-F = 0
  · rw [hz,natDegree_zero];omega
  exact h.below (piv.mem (V.sub_mem hf.mem hF) hz)
    (monic_difference hf.normal hm he hd (by have := hf.positive;omega))

lemma repeat_bound (hist : History b k V) (piv : Pivots V D)
    (hf : Clean V f) (hg : Clean V g) (hn : f*g ∉ V) (hw : w ∈ V)
    (hz : (f*g-w).natDegree ∉ D) :
    RepeatBound D f.natDegree g.natDegree (f*g-w).natDegree := by
  intro q h ha hb hd
  obtain ⟨F,hF,G,hG,mF,mG,dF,dG,prod⟩ := high_witness hist piv h hd
  have hf' := low_diff piv h hf hF mF ha dF
  have hg' := low_diff piv h hg hG mG hb dG
  have hu : (f*g-F*G).natDegree ≤ q.y+q.u := by
    rw [show f*g-F*G = (f-F)*g+F*(g-G) by ring]
    exact (natDegree_add_le ..).trans (max_le (natDegree_mul_le.trans (by omega))
      (natDegree_mul_le.trans (by omega)))
  have hm : f*g-F*G ∈ adjoin V (f*g-w) :=
    by rw [← adjoin_sub (f*g) hw];exact (adjoin V (f*g)).sub_mem (new_mem _ _) (old_mem prod)
  have ho : f*g-F*G ∉ V := fun h => hn (by simpa using V.add_mem h prod)
  exact (new_pivot_le piv hz hm ho).trans hu

end
end MultiplicationBudget.KhanSieve
