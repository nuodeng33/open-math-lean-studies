import KSFullPinRing

namespace KSPin
open Filter Topology KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {p : V} {i j d : ℤ}

/-- The same neighbourhood works for all coordinates. A condition only
on the individual germs in each factor would be weaker. -/
def defined (p : V) (S : Model M) (A : Weight M) (i : ℤ) (f : V → M) :=
  ∀ᶠ z in 𝓝 p, f z ∈ A i ∧ S.ok z f

variable {f g : V → M} {a : V → ℂ}

theorem defined.atPt (h : defined p S A i f) : f p ∈ A i ∧ S.ok p f :=
  h.self_of_nhds

theorem allConst (p : V) (S : Model M) (x : A i) : defined p S A i (fun _ => x.val) :=
  Eventually.of_forall fun z => ⟨x.property,S.constant z _⟩

theorem defined.add (h : defined p S A i f) (t : defined p S A i g) :
    defined p S A i (f+g) := by
  filter_upwards [h,t] with z r s
  exact ⟨Submodule.add_mem _ r.1 s.1,S.add r.2 s.2⟩

theorem defined.scale (h : germ p a) (t : defined p S A i f) :
    defined p S A i (a • f) := by
  filter_upwards [eventually_eventually_nhds.mpr h,t] with z r s
  exact ⟨Submodule.smul_mem _ (a z) s.1,S.scale r s.2⟩

theorem defined.congr (h : defined p S A i f) (e : f =ᶠ[𝓝 p] g) : defined p S A i g := by
  filter_upwards [h,e,eventually_eventually_nhds.mpr e] with z r s a
  exact ⟨s ▸ r.1,S.equal r.2 a⟩

theorem defined.apply {F : V → M →+ N} (u : KSSections.Map S T A B d F)
    (h : defined p S A i f) {l : ℤ} (e : i+d=l) :
    defined p T B l (fun z => F z (f z)) := by
  subst l
  filter_upwards [h] with z t
  exact ⟨(u.graded z).degree i _ t.1,u.regular.sends t.2⟩

end
end KSPin