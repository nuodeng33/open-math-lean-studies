import KSFullBladeGenerating

namespace KSBlade
open Filter Topology KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

variable {I : Type}

/-- Coordinates on the entire stalk at p, without any uniform choice of
neighbourhood for different input germs. -/
def coordinate (p : V) (A : Weight M) (i : ℤ) (q : M →ₗ[ℂ] ℂ) :
    piece p (simple M) A i →ₗ[R p] Germ (𝓝 p) ℂ where
  toFun x := Germ.map q x.val
  map_add' x y := by
    obtain ⟨f,u,rfl⟩ := present x
    obtain ⟨g,v,rfl⟩ := present y
    rw [←added]
    change ((q ∘ (f+g)) : Germ (𝓝 p) ℂ) = (q ∘ f + q ∘ g : V → ℂ)
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => map_add q _ _
  map_smul' r x := by
    obtain ⟨g,u,rfl⟩ := presents r
    obtain ⟨f,v,rfl⟩ := present x
    rw [←scaled,RingHom.id_apply]
    change ((q ∘ (g • f)) : Germ (𝓝 p) ℂ) = (g • (q ∘ f) : V → ℂ)
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => map_smul q _ _

variable (b : Module.Basis I ℂ (A i))

def dual (j : I) : M →ₗ[ℂ] ℂ :=
  (b.coord j).comp (A i).subtype.leftInverse

theorem onBasis (j l : I) [DecidableEq I] :
    dual b j (b l).val=if l=j then 1 else 0 := by
  have q : (A i).subtype.leftInverse (b l).val=b l :=
    LinearMap.leftInverse_apply_of_inj (A i).ker_subtype (b l)
  rw [dual,LinearMap.comp_apply,q,Module.Basis.coord_apply,Module.Basis.repr_self,
    Finsupp.single_apply]
  by_cases h : j=l
  · rw [ite_eq_left h,ite_eq_left h.symm]
  rw [ite_eq_right h,ite_eq_right (Ne.symm h)]

def generator (p : V) (l : I) := constant p (simple M) (b l)
theorem extract (p : V) (j l : I) [DecidableEq I] :
    coordinate p A i (dual b j) (generator b p l)=if l=j then 1 else 0 := by
  change ((fun _ : V => dual b j (b l).val) : Germ (𝓝 p) ℂ) = _
  by_cases h : l=j
  · rw [ite_eq_left h,onBasis,ite_eq_left h];rfl
  rw [ite_eq_right h,onBasis,ite_eq_right h];rfl

end
end KSBlade