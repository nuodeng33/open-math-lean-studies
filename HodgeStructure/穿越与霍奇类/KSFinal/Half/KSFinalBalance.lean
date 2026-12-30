import KSFinalPairedCost

namespace KSFinal
noncomputable section

variable {K X I : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup X] [Module K X]


namespace Energy
variable (G : Energy K X) (T S : Module.End K X) (c d : K)

/-- Averaging at scale c, using a single positive division. -/
def balance (hc : 0 < c) : Energy K X where
  B := LinearMap.mk₂ K
    (fun x y => (G.B x y + G.B (T x) (T y) / c) / 2)
    (fun x y z => by simp only [map_add,LinearMap.add_apply];ring)
    (fun r x y => by simp only [map_smul,LinearMap.smul_apply,smul_eq_mul];ring)
    (fun x y z => by simp only [map_add];ring)
    (fun r x y => by simp only [map_smul,smul_eq_mul];ring)
  symm x y := by
    change (G.B x y + G.B (T x) (T y) / c) / 2 =
      (G.B y x + G.B (T y) (T x) / c) / 2
    rw [G.symm x y,G.symm (T x)]
  pos x hx := by
    change 0 < (G.B x x + G.B (T x) (T x) / c) / 2
    exact div_pos (add_pos_of_pos_of_nonneg (G.pos _ hx)
      (div_nonneg (G.nonneg _) hc.le)) (by norm_num)

theorem balance_val (hc : 0 < c) (x y : X) :
    (G.balance T c hc).B x y = (G.B x y + G.B (T x) (T y) / c) / 2 := rfl

theorem balance_keeps (hc : 0 < c)
    (h : ∀ x y, G.B (T (S x)) (T (S y)) = d * G.B (T x) (T y))
    (hs : G.similar S d) : (G.balance T c hc).similar S d := by
  intro x y
  rw [balance_val,balance_val,hs,h]
  ring

theorem balance_pair (hc : 0 < c)
    (h : (∀ x, T (S x) = S (T x)) ∨ (∀ x, T (S x) = -(S (T x))))
    (hs : G.similar S d) : (G.balance T c hc).similar S d := by
  apply G.balance_keeps T S c d hc _ hs
  intro x y
  rcases h with h|h
  · rw [h,h,hs]
  · rw [h,h,map_neg,map_neg,LinearMap.neg_apply,neg_neg,hs]

theorem balance_new (hc : 0 < c) (r : K)
    (h : ∀ x, T (T x) = r • x) (hs : r^2 = c^2) :
    (G.balance T c hc).similar T c := by
  intro x y
  rw [balance_val,balance_val,h,h,map_smul,map_smul,LinearMap.smul_apply,smul_eq_mul,
     smul_eq_mul,← mul_assoc r r,← pow_two,hs]
  field_simp
  ring

/-- A finite system of pairwise commuting or anticommuting similarities
    admits a common positive definite form over the original ordered field. -/
theorem simultaneous [Fintype I] (T : I → Module.End K X) (ν : I → K)
    (hn : ∀ i, ν i ≠ 0) (hs : ∀ i x, T i (T i x) = ν i • x)
    (hc : ∀ i j, (∀ x, T i (T j x) = T j (T i x)) ∨
      (∀ x, T i (T j x) = -(T j (T i x)))) (G₀ : Energy K X) :
    ∃ H : Energy K X, ∀ i, H.similar (T i) |ν i| := by
  classical
  have aux (s : Finset I) : ∃ H : Energy K X, ∀ i ∈ s, H.similar (T i) |ν i| := by
    induction s using Finset.induction_on with
    | empty => exact ⟨G₀,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨H,hH⟩ := ih
      have hp := abs_pos.mpr (hn i)
      refine ⟨H.balance (T i) _ hp,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|h
      · exact H.balance_new _ _ hp _ (hs _) (sq_abs _).symm
      · exact H.balance_pair _ _ _ _ hp (hc _ _) (hH _ h)
  simpa only [Finset.mem_univ,forall_const] using aux Finset.univ

end Energy

end
end KSFinal
