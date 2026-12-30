import RelayNorm

open Module LinearMap
noncomputable section
namespace Relay

variable {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

variable {B : Form K V} {P : End K V} {A : Submodule K (End K V)}


def atVec (x : V) : End K V →ₗ[K] V where
  toFun f := f x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def testSpace (A : Submodule K (End K V)) (P : End K V) (x : V) :=
  A.map (P.comp (atVec x))

theorem introduced (one : 1 ∈ A) (P : End K V) (x : V) :
    P x ∈ testSpace A P x :=
  ⟨1,one,rfl⟩

theorem stable (m : ∀ u ∈ A, P*u ∈ A) (x : V) :
    ∀ v ∈ testSpace A P x, P v ∈ testSpace A P x := by
  rintro _ ⟨u,h,rfl⟩
  exact ⟨P*u,m u h,rfl⟩

theorem no_kernel (self : ∀ x y, B.b x (P y) = B.b (P x) y)
    {v : V} (h : v ∈ range P) (z : P v = 0) : v = 0 := by
  obtain ⟨u,rfl⟩ := h
  apply B.sep
  rw [← self,z,B.van]

end Relay
end
