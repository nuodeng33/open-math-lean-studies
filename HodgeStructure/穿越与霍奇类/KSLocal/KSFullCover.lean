import KSFullContact

namespace KSLocal
open KSKoszul
universe u v w t r

structure Domain where
  R : Type u
  ring : CommRing R
  f : R × R
  g : R × R
  regular : letI := ring; Sequence f g R

attribute [instance] Domain.ring

structure Cover where
  index : ℕ → Type w
  patch : ∀ p, index p → Domain.{u}

structure Frame (D : Domain) (T : Type t) (I : Type r)
    [AddCommGroup T] [Fintype I] [DecidableEq I] where
  S : Type v
  ring : CommRing S
  cap : letI := ring; Support D.f D.g S
  L : letI := ring; Reflection T I S
  v : KSLocal.Chart T

attribute [instance] Frame.ring

variable (C : Cover) (I : Type*) [Fintype I] [DecidableEq I]

namespace Domain
variable (D : Domain)

def mixed : KSKoszul.Chart where
  R := D.R
  ring := D.ring
  M := Module.End D.R (PairBox I D.R)
  group := inferInstance
  action := inferInstance
  f := D.f
  g := D.g
  regular := sequenceFree D.regular _

def source : KSKoszul.Chart where
  R := D.R
  ring := D.ring
  M := FourBox I D.R
  group := inferInstance
  action := inferInstance
  f := D.f
  g := D.g
  regular := sequencePi (sequencePi (sequencePi (sequencePi D.regular I) I) I) I

def target : KSKoszul.Chart where
  R := D.R
  ring := D.ring
  M := FourBox I D.R →ₗ[D.R] D.R
  group := inferInstance
  action := inferInstance
  f := D.f
  g := D.g
  regular := sequenceFree D.regular _

noncomputable def poly (K : Type*) [Field K] : Domain where
  R := Local K
  ring := inferInstance
  f := f₀ K
  g := g₀ K
  regular := polynomialSequence K

end Domain

namespace Cover

def mix : Atlas := ⟨C.index, fun p i => (C.patch p i).mixed I⟩
def out : Atlas := ⟨C.index, fun p i => (C.patch p i).source I⟩
def inn : Atlas := ⟨C.index, fun p i => (C.patch p i).target I⟩

end Cover
end KSLocal

namespace KSKoszul.Descent
variable {A : Atlas} (L : Descent A)

def Cycle (x : A.Total) := A.hom 4 x ∧ L.D x = 0
def ZeroClass (x : A.Total) := ∃ b, A.hom 3 b ∧ L.D b = x
def EqualNonzero (x y : A.Total) :=
  L.ZeroClass (x-y) ∧ ¬ L.ZeroClass x ∧ ¬ L.ZeroClass y

theorem equalClasses {x y : A.Total} (hx : L.Cycle x) (hy : L.Cycle y)
    (e : A.supported (x-y)) : L.ZeroClass (x-y) := by
  exact (L.detect (n:=4) le_rfl (A.homSub hx.1 hy.1)
          (by rw [map_sub,hx.2,hy.2,sub_zero])).mpr e

theorem nonzeroClasses {x y : A.Total} (hx : L.Cycle x) (hy : L.Cycle y)
    (e : A.supported (x-y)) (z : ¬ A.supported x) : L.EqualNonzero x y := by
  refine ⟨L.equalClasses hx hy e,?_,?_⟩
  · rintro ⟨b,_,rfl⟩
    exact z (L.classZero _)
  rintro ⟨b,_,rfl⟩
  apply z
  intro i
  have k := combinedAdd (e i) (L.classZero b i)
  simpa only [Pi.sub_apply,sub_add_cancel] using k

end KSKoszul.Descent
