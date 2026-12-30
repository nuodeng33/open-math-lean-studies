import KSFullDetectionComplete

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

/-- The ring at an actual lift p of a point of the torus. -/
def scalarRing (p : V) : Subring (Germ (𝓝 p) ℂ) where
  carrier := {r | ∃ f : V → ℂ, germ p f ∧ (f : Germ (𝓝 p) ℂ) = r}
  zero_mem' := ⟨_,scalar 0,rfl⟩
  one_mem' := ⟨_,scalar 1,rfl⟩
  add_mem' := by rintro _ _ ⟨_,h,rfl⟩ ⟨_,t,rfl⟩;exact ⟨_,h.add t,rfl⟩
  mul_mem' := by rintro _ _ ⟨_,h,rfl⟩ ⟨_,t,rfl⟩;exact ⟨_,h.mul t,rfl⟩
  neg_mem' := by rintro _ ⟨_,h,rfl⟩; exact ⟨_,h.neg,rfl⟩

abbrev R (p : V) := ↥(scalarRing p)

theorem atZero : scalarRing 0 = KSGerm.holomorphic := rfl

def scalarOf {f : V → ℂ} (h : germ p f) : R p := ⟨(f : Germ (𝓝 p) ℂ),f,h,rfl⟩

theorem presents (r : R p) : ∃ f : V → ℂ, ∃ h : germ p f, scalarOf h = r := by
  obtain ⟨f,h,e⟩ := r.property
  exact ⟨f,h,Subtype.ext e⟩

theorem scalarEq {f g : V → ℂ} {h : germ p f} {t : germ p g} :
    scalarOf h = scalarOf t ↔ f =ᶠ[𝓝 p] g := by
  rw [←Subtype.val_inj]
  exact Germ.coe_eq

def const (p : V) : ℂ →+* R p where
  toFun c := scalarOf (scalar c)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def scalarRep (r : R p) : V → ℂ := Classical.choose (presents r)

theorem chosen (r : R p) : ∃ h : germ p (scalarRep r), scalarOf h=r :=
  Classical.choose_spec (presents r)

theorem valueOf {f : V → ℂ} (h : germ p f) : scalarRep (scalarOf h) p=f p :=
  have ⟨_,e⟩ := chosen (scalarOf h)
  (scalarEq.mp e).self_of_nhds

def evaluate (p : V) : R p →+* ℂ where
  toFun r := scalarRep r p
  map_zero' := valueOf (scalar 0)
  map_one' := valueOf (scalar 1)
  map_add' r s := by
    obtain ⟨_,h,rfl⟩ := presents r
    obtain ⟨_,t,rfl⟩ := presents s
    exact (valueOf (h.add t)).trans (congrArg₂ (·+·) (valueOf h).symm (valueOf t).symm)
  map_mul' r s := by
    obtain ⟨_,h,rfl⟩ := presents r
    obtain ⟨_,t,rfl⟩ := presents s
    exact (valueOf (h.mul t)).trans (congrArg₂ (·*·) (valueOf h).symm (valueOf t).symm)

theorem evaluateConst (c : ℂ) : evaluate p (const p c)=c := valueOf (scalar c)

end
end KSPin