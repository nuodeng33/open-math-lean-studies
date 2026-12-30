import ReachBracket

namespace RelativeSp
open Module
noncomputable section
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
variable {β : LinearMap.BilinForm K V} {A B : Module.End K V} {x y z : V}
variable {L : Submodule K (Module.End K V)}

variable [FiniteDimensional K V]

theorem separate (hn : β.Nondegenerate) (h : ∀ u, β x u = β y u) : x = y := by
  apply (β.toDual hn).injective
  ext u
  exact h u

theorem fullBasis {I : Type*} [Fintype I] (b : Basis I K V)
    (hn : β.Nondegenerate) (ha : skew β) (ht : tangent β A) :
    (∑ i, S β ((β.toDual hn).symm (b.coord i)) (A (b i))) = (2 : K) • A := by
  let u (i : I) := (β.toDual hn).symm (b.coord i)
  have h (i : I) (x : V) : β (u i) x = b.repr x i :=
    LinearMap.BilinForm.apply_toDual_symm_apply _ _
  have g (x : V) : (∑ i, β (u i) x • A (b i)) = A x := by
    simp_rw [h, ← map_smul, ← map_sum, b.sum_repr]
  have p (x : V) : (∑ i, β (A (b i)) x • u i) = A x := by
    apply separate hn
    intro y
    have hy := congrArg (fun t : V => β t x) (g y)
    simp only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,h] at hy ⊢
    rw [ht x y,ha x (A y),neg_neg,← hy]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  ext x
  rw [LinearMap.sum_apply,LinearMap.smul_apply]
  change (∑ i, S β (u i) (A (b i)) x) = _
  simp only [applyS,Finset.sum_add_distrib,g,p,two_smul]

theorem full [CharZero K] (hn : β.Nondegenerate) (ha : skew β)
    (h : ∀ x y, S β x y ∈ L) (ht : tangent β A) : A ∈ L := by
  apply (L.smul_mem_iff (show (2:K) ≠ 0 from two_ne_zero)).mp
  rw [←fullBasis (Module.finBasis K V) hn ha ht]
  exact Submodule.sum_mem L fun _ _ => h _ _

end
end RelativeSp
