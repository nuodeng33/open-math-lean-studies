import KSFullFibreConstants

namespace KSFibre
open Filter Topology KSRegular KSSections
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

variable {U W Y : Open}
  {A : Weight M} {i : ℤ}

variable {p : V} {u v : V → M}

variable (r : M →ₗ[ℂ] A i) (S : Model M) (T : Model N) (B : Weight N) (j : ℤ)

/-- In any sufficiently small neighbourhood every module-linear map,
whether or not it is specified by pointwise data, has the same value at
the point on a section and on the constant vector with that value. -/
def test (r : M →ₗ[ℂ] A i) (S : Model M) (T : Model N) (B : Weight N) (j : ℤ)
    (u : V → M) (z : U) :=
  ∃ x : degree U S A i, (∀ y, x.val y=(r (u y.val)).val) ∧
    ∀ F : degree U S A i →ₗ[ring U] degree U T B j,
      (F x).val z=(F (const U S A i (r (u z.val)))).val z

theorem add (z : U) (h : test r S T B j u z) (k : test r S T B j v z) :
    test r S T B j (u+v) z := by
  obtain ⟨x,a,b⟩ := h
  obtain ⟨y,c,d⟩ := k
  refine ⟨x+y,?_,?_⟩
  · intro w
    change x.val w + y.val w = (r (u w.val+v w.val)).val
    rw [a,c,map_add]
    rfl
  intro F
  rw [Pi.add_apply,map_add r,sum,map_add,map_add]
  change (F x).val z + (F y).val z =
    (F (const U S A i (r (u z.val)))).val z + (F (const U S A i (r (v z.val)))).val z
  rw [b,d]

theorem scale (z : U) (f : V → ℂ) (e : ∀ z ∈ U, KSGerm.goodAt f z)
    (h : test r S T B j u z) :
    test r S T B j (fun w => f w • u w) z := by
  obtain ⟨x,a,b⟩ := h
  refine ⟨coefficient f e • x,?_,?_⟩
  · intro w
    change f w.val • x.val w = (r (f w.val • u w.val)).val
    rw [a,map_smul]
    rfl
  intro F
  rw [map_smul r,smul,map_smul,map_smul]
  change f z.val • (F x).val z = f z.val • (F (const U S A i (r (u z.val)))).val z
  rw [b]

end
end KSFibre