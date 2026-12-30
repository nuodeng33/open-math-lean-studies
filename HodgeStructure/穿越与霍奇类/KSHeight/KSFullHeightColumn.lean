import KSFullHeightWeights

namespace KSHeight
open KSSeed KSOuter KSDegree Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter.Atlas
variable {I B J : Type*} [Fintype B] [Fintype I] [DecidableEq I] [Fintype J]
   [DecidableEq J]

theorem pick {w : Pair → Bits I → ℂ} (n : ∃ u z, w z u ≠ 0) (b : I → Bool) :
    ∃ u : Bits I, (∃ z, w z u ≠ 0) ∧
       ∀ v, (∃ z, w z v ≠ 0) → (support b v).card ≤ (support b u).card := by
  classical
  let S := univ.filter fun u => ∃ z, w z u ≠ 0
  obtain ⟨u,h⟩ := n
  have e : S.Nonempty := ⟨u,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  obtain ⟨v,hv,r⟩ := S.exists_max_image (fun i => (support b i).card) e
  exact ⟨v,(mem_filter.mp hv).2,fun x p => r _ (mem_filter.mpr ⟨mem_univ _,p⟩)⟩

namespace Data
variable (D : Data I B) (L : Multiplier B)

theorem cap (t : Ambient B) (c : B → ℤ) (Q : Line) (w : Pair → Bits I → ℂ)
    (p : ∀ u, Differentiable ℂ (fun z => w z u))
    (e : ∀ a z, total D.slots L (raise c a) (tracePoint t c z) *ᵥ w z =
       Q.F a z • w (z+displacement a)) (n : ∃ u z, w z u ≠ 0) :
    test Q ≤ D.score L t c := by
  obtain ⟨u,⟨x,hx⟩,h⟩ := pick n D.dual
  have r : Scalar ((D.layer L t c u).ratio Q) (fun z => w z u) := by
    refine ⟨p u,?_⟩
    intro a z
    have q := congrFun (e a z) u
    rw [Matrix.mulVec,dotProduct,Finset.sum_eq_single u] at q
    · rw [D.value,Pi.smul_apply,smul_eq_mul] at q
      change w _ u = (D.layer L t c u).F a z / Q.F a z * w z u
      rw [div_mul_eq_mul_div,eq_div_iff (Q.unit _ _)]
      exact (mul_comm _ _).trans q.symm
    · intro v _ d
      by_cases k : w z v = 0
      · rw [k,mul_zero]
      rw [D.band L _ _ _ _ (h v ⟨z,k⟩) d,zero_mul]
    intro k
    exact False.elim (k (Finset.mem_univ _))
  have k := positive r x hx
  rw [test,Line.ratioD] at k
  exact (sub_nonneg.mp k).trans (D.levelUpper L t c u)

omit [Fintype J] [DecidableEq J] in
theorem topColumn (t : Ambient B) (c : B → ℤ) (A : Matrix (Bits J) (Bits I) ℂ)
    (v : Bits J) (a : Period) (z : Pair) :
    (A * total D.slots L (raise c a) (tracePoint t c z)) v (origin D.dual) =
      (D.layer L t c (origin D.dual)).F a z * A v (origin D.dual) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (origin D.dual)]
  · rw [D.value,mul_comm]
  · intro i _ h
    rw [D.band L _ _ _ _ (rootLe _ _) (Ne.symm h),mul_zero]
  intro h
  exact False.elim (h (mem_univ _))

end Data

end
end KSHeight