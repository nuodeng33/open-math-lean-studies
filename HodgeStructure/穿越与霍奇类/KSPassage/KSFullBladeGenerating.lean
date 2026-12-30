import KSFullStemModuleLimit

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

def constSpan (p : V) (A : Weight M) (i : ℤ) :=
  Submodule.span (R p) (Set.range (fun x : A i => constant p (simple M) x))

/-- Retract every temporary vector to the prescribed homogeneous degree.
No global boundedness of supports is needed. -/
theorem expand (q : M →ₗ[ℂ] A i) {f : V → M} (h : FiniteAt p f) :
    ∃ x ∈ constSpan p A i, x.val = ((fun z => (q (f z)).val) : Germ (𝓝 p) M) := by
  induction h with
  | constant y =>
    exact ⟨_,Submodule.subset_span (Set.mem_range_self (q y)),rfl⟩
  | @add u v _ _ a b =>
    obtain ⟨x,m,t⟩ := a
    obtain ⟨y,n,r⟩ := b
    refine ⟨x+y,Submodule.add_mem _ m n,?_⟩
    change x.val + y.val = _
    rw [t,r]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => congrArg Subtype.val (map_add q (u z) (v z)).symm
  | @scale g u e _ a =>
    obtain ⟨x,m,t⟩ := a
    refine ⟨scalarOf e • x,Submodule.smul_mem _ _ m,?_⟩
    change (g : Germ (𝓝 p) ℂ) • x.val = _
    rw [t]
    apply Germ.coe_eq.mpr
    exact Eventually.of_forall fun z => congrArg Subtype.val (map_smul q (g z) (u z)).symm
  | equal _ e a =>
    obtain ⟨x,m,t⟩ := a
    refine ⟨x,m,t.trans (Germ.coe_eq.mpr ?_)⟩
    filter_upwards [e] with z d
    rw [d]

theorem generated (x : piece p (simple M) A i) : x ∈ constSpan p A i := by
  obtain ⟨f,h,rfl⟩ := present x
  let q := (A i).subtype.leftInverse
  obtain ⟨y,m,w⟩ := expand q (show FiniteAt p f from h.atPt.2)
  have t : y = mk h := by
    apply Subtype.ext
    refine w.trans (Germ.coe_eq.mpr ?_)
    filter_upwards [h] with z v
    have c : q (f z)=⟨f z,v.1⟩ :=
      LinearMap.leftInverse_apply_of_inj (A i).ker_subtype (⟨f z,v.1⟩ : A i)
    exact congrArg Subtype.val c
  exact t ▸ m

end
end KSBlade