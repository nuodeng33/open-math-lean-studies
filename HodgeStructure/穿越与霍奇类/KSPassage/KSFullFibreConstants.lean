import KSFullSectionsCompare

namespace KSFibre
open Filter Topology KSRegular KSSections
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

variable {U W Y : Open} {S : Model M} {T : Model N}
  {A : Weight M} {B : Weight N} {i j : ℤ}

variable {p : V} {u v : V → M}

theorem shrink {Q : V → Prop} (h : ∀ᶠ z in 𝓝 p, Q z) :
    ∃ U : Open, p ∈ U ∧ ∀ z ∈ U, Q z := by
  obtain ⟨s,k,o,a⟩ := mem_nhds_iff.mp h
  exact ⟨⟨s,o⟩,a,fun _ e => k e⟩

def const (U : Open) (S : Model M) (A : Weight M) (i : ℤ) (x : A i) :
    degree U S A i :=
  ⟨fun _ => x.val,fun _ => x.property,by
    intro z e
    apply S.equal (S.constant z x.val)
    filter_upwards [U.isOpen.mem_nhds e] with y d
    exact (inside U (fun _ => x.val) d).symm⟩

def scalar (U : Open) (c : ℂ) : ring U :=
  ⟨fun _ => c,by
    intro z e
    apply (KSRegular.scalar c).congr
    filter_upwards [U.isOpen.mem_nhds e] with y d
    exact (inside U (fun _ => c) d).symm⟩

theorem sum (x y : A i) :
    const U S A i (x+y) = const U S A i x + const U S A i y := rfl

theorem smul (x : A i) (c : ℂ) :
    const U S A i (c • x) = scalar U c • const U S A i x := rfl

def coefficient (f : V → ℂ) (e : ∀ z ∈ U, KSGerm.goodAt f z) : ring U :=
  ⟨fun z => f z.val,by
    intro z a
    have h : germ z f := by
      filter_upwards [U.isOpen.mem_nhds a] with y b
      exact e y b
    apply h.congr
    filter_upwards [U.isOpen.mem_nhds a] with y d
    exact (inside U (fun z => f z.val) d).symm⟩

end
end KSFibre