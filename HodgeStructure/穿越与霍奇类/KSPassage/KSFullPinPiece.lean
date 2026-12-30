import KSFullPinDefined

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

def piece (p : V) (S : Model M) (A : Weight M) (i : ℤ) :
    Submodule (R p) (Germ (𝓝 p) M) where
  carrier := {x | ∃ f : V → M, defined p S A i f ∧ (f : Germ (𝓝 p) M)=x}
  zero_mem' := ⟨_,allConst p S (0 : A i),rfl⟩
  add_mem' := by
    rintro _ _ ⟨_,h,rfl⟩ ⟨_,t,rfl⟩
    exact ⟨_,h.add t,rfl⟩
  smul_mem' := by
    rintro r _ ⟨_,t,rfl⟩
    obtain ⟨_,h,rfl⟩ := presents r
    exact ⟨_,defined.scale h t,rfl⟩

variable {f g : V → M} {a : V → ℂ}

def mk (h : defined p S A i f) : piece p S A i := ⟨(f : Germ (𝓝 p) M),f,h,rfl⟩

theorem eq {h : defined p S A i f} {t : defined p S A i g} :
    mk h=mk t ↔ f =ᶠ[𝓝 p] g := by
  rw [←Subtype.val_inj]
  exact Germ.coe_eq

theorem present (x : piece p S A i) : ∃ f : V → M, ∃ h : defined p S A i f, mk h=x := by
  obtain ⟨u,h,e⟩ := x.property
  exact ⟨u,h,Subtype.ext e⟩

theorem added (h : defined p S A i f) (t : defined p S A i g) :
    mk (h.add t) = mk h + mk t := rfl

theorem scaled (h : germ p a) (t : defined p S A i f) :
    mk (defined.scale h t)=scalarOf h • mk t := rfl

def constant (p : V) (S : Model M) (x : A i) : piece p S A i := mk (allConst p S x)

theorem constZero : constant p S (0:A i)=0 := rfl

theorem constAdd (x y : A i) : constant p S (x+y)=constant p S x + constant p S y := rfl

theorem constScale (r : ℂ) (x : A i) : constant p S (r • x)=const p r • constant p S x := rfl

end
end KSPin