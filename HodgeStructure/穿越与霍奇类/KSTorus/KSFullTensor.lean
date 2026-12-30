import KSFullRiemann

namespace KSTorus
open KSClifford KSEnergy Finset
open scoped Matrix Manifold ContDiff
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]

namespace Mark
variable (P : Mark N)

def bilan (Z : Mat ℤ N) : P.Space →ₗ[ℝ] P.Space →ₗ[ℝ] ℝ where
  toFun x := {
    toFun := P.form Z x
    map_add' := by
      intro y z
      rw [form,P.inverseAddition,read₂,Matrix.mulVec_add,dotProduct_add]
      rfl
    map_smul' := by
      intro r y
      have e : P.home.symm (r • y) = r • P.home.symm y := map_smul P.realModel.symm _ _
      rw [form,e,read₂,Matrix.mulVec_smul,dotProduct_smul,RingHom.id_apply]
      rfl }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    change P.form Z (x+y) z = P.form Z x z + P.form Z y z
    rw [form,P.inverseAddition,read₂,add_dotProduct]
    rfl
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro z
    change P.form Z (r • x) z = r • P.form Z x z
    have e : P.home.symm (r • x) = r • P.home.symm x := map_smul P.realModel.symm _ _
    rw [form,e,read₂,smul_dotProduct]
    rfl

theorem complexTorus :
    CompactSpace (T N) ∧ ConnectedSpace (T N) ∧ T2Space (T N) ∧
    SecondCountableTopology (T N) ∧ LieAddGroup 𝓘(ℂ,P.Space) ω (T N) ∧
    2 * Module.finrank ℂ P.Space = Fintype.card N ∧
    Function.Surjective P.exp ∧ (∀ v, P.exp v = 0 ↔ ∃ a : N → ℤ, P.home (lattice a) = v) := by
  refine ⟨inferInstance,inferInstance,inferInstance,inferInstance,P.lie,P.dimension,?_,?_⟩
  · intro t
    obtain ⟨x,hx⟩ := lift t
    exact ⟨P.home x,(P.expHome _).trans hx⟩
  intro v
  change proj (P.home.symm v) = 0 ↔ _
  rw [kernelProj]
  exact exists_congr fun _ => P.home.toEquiv.eq_symm_apply

def four (q : Tensor ℝ N) (x y z t : P.Space) :=
  read₄ q (P.home.symm x) (P.home.symm y) (P.home.symm z) (P.home.symm t)

theorem pullFour {U : Mark N} {Z : Mat ℤ N} (i : Isogeny P U Z)
    {q : Tensor ℝ N} {r : ℝ} (h : scales (R (Q Z)) r q) (x y z t : P.Space) :
    U.four q (P.linearLift U i.linear x) (P.linearLift U i.linear y)
      (P.linearLift U i.linear z) (P.linearLift U i.linear t) = r * P.four q x y z t := by
  simp only [four,P.linearRead U i.linear]
  exact h _ _ _ _

end Mark

omit [DecidableEq N] in
theorem scaleWeight {K : Type*} [Field K] {q : Tensor K N} {r : K} {A : Mat K N}
    (h : scales A r q) (p : K) : scales (p • A) (p^4*r) q := by
  intro x y z t
  rw [Matrix.transpose_smul,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
    Matrix.smul_mulVec,mul_assoc,←h x y z t]
  simp only [read₄,Pi.smul_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ =>
     sum_congr rfl (fun k _ => sum_congr rfl (fun l _ => ?_))))
  ring

end
end KSTorus
