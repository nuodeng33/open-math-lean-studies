import BeamSharp
namespace Sections
open Module Submodule
noncomputable section
variable {k : Type*} [Field k] {A : Type*} [CommRing A] [Algebra k A]

def Mirror (k : Type*) [Field k] (A : Type*) [CommRing A] [Algebra k A] :=
  A × Dual k A

namespace Mirror
instance : AddCommGroup (Mirror k A) := inferInstanceAs (AddCommGroup (A × Dual k A))
instance : Module k (Mirror k A) := inferInstanceAs (Module k (A × Dual k A))

def piA : Mirror k A →ₗ[k] A := LinearMap.fst k A (Dual k A)
def piD : Mirror k A →ₗ[k] Dual k A := LinearMap.snd k A (Dual k A)
def upA : A →ₗ[k] Mirror k A := LinearMap.inl k A (Dual k A)
def upD : Dual k A →ₗ[k] Mirror k A := LinearMap.inr k A (Dual k A)

def act (a : A) (f : Dual k A) : Dual k A := f.comp (Algebra.lmul k A a)

theorem act_apply (a : A) (f : Dual k A) (x : A) : act a f x = f (a*x) := rfl

theorem mirror_ext {x y : Mirror k A} (hp : piA x = piA y)
    (hd : ∀ t, piD x t = piD y t) : x=y :=
  Prod.ext hp (LinearMap.ext hd)

instance : Mul (Mirror k A) := ⟨fun x y =>
  (piA x * piA y,act (piA x) (piD y)+act (piA y) (piD x))⟩
instance : One (Mirror k A) := ⟨(1,0)⟩

end Mirror
end
end Sections
