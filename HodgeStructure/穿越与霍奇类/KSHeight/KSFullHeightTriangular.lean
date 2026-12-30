import KSFullHeightProduct

namespace KSHeight
open KSSeed KSOuter KSDegree Finset
open scoped Matrix Manifold ContDiff
noncomputable section

theorem firstEntry (L : LatticeMap) (a : Period) (x : Pair) :
    L.twist a x 0 0 = (L.factor a x)⁻¹^2 ∧
    L.twist a x 1 0 = 0 ∧ L.twist a x 1 1 = (L.factor a x)^2 := by
  have f := L.firstLine a x 1
  have r := L.lastLine a x ![0,1]
  exact ⟨by simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun f 0,
    by simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using congrFun f 1,
    by simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_two] using r⟩

theorem opposite (L : LatticeMap) (b : Bool) (a : Period) (x : Pair) (u : Fin 2)
    (e : u ≠ head b) : KSOuter.block L b a x u (head b) = 0 := by
  have q := (firstEntry L a x).2.1
  cases b <;> fin_cases u <;> simp [KSOuter.block,dress,dualMatrix,head,q] at e ⊢

theorem diagonal (L : LatticeMap) (b : Bool) (a : Period) (x : Pair) (u : Fin 2) :
    KSOuter.block L b a x u u = (stripe (detLine L) b u).F a x := by
  obtain ⟨f,_,h⟩ := firstEntry L a x
  cases b <;> fin_cases u <;>
    simp [KSOuter.block,dress,dualMatrix,head,stripe,Line.ratio,Line.product,detLine,
      zeroLine,f,h,pow_two]

variable {I : Type*} [Fintype I]

def origin (b : I → Bool) : Bits I := fun i => head (b i)
def support (b : I → Bool) (u : Bits I) := Finset.univ.filter fun i => u i ≠ head (b i)

omit [Fintype I] in
theorem collapse (b : I → Bool) (u v : Bits I)
    (e : ∀ i, u i ≠ head (b i) ↔ v i ≠ head (b i)) : u = v := by
  funext i
  have h := e i
  omega

theorem narrower {L : I → LatticeMap} {a : I → Period} {x : I → Pair}
    {b : I → Bool} {u v : Bits I}
    (p : tensor (fun i => KSOuter.block (L i) (b i) (a i) (x i)) u v ≠ 0) :
    support b u ⊆ support b v := by
  intro i hi
  obtain ⟨h₀,h₁⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨h₀,?_⟩
  intro r
  apply p
  rw [tensor,Matrix.of_apply]
  apply prod_eq_zero h₀
  rw [r,opposite _ _ _ _ _ h₁]

theorem triangular {L : I → LatticeMap} {a : I → Period} {x : I → Pair}
    {b : I → Bool} {u v : Bits I}
    (p : tensor (fun i => KSOuter.block (L i) (b i) (a i) (x i)) u v ≠ 0)
    (e : (support b v).card ≤ (support b u).card) : u=v := by
  have k := Finset.eq_of_subset_of_card_le (narrower p) e
  apply collapse b
  intro i
  simpa [support] using (show i ∈ support b u ↔ i ∈ support b v by rw [k])

theorem root (b : I → Bool) : support b (origin b) = ∅ := by simp [support,origin]

end
end KSHeight