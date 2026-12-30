import KSFullAmbientHol

namespace KSAmbient
open KSGerm Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

def transport (A : U →L[ℂ] V) : R →+* S where
  toFun p := ⟨p.val.compTendsto A (forward A),by
    obtain ⟨f,h,hf⟩ := p.property
    rw [←hf]
    exact ⟨_,large h A,rfl⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' := by
    intro p q
    obtain ⟨_,_,rfl⟩ := presents p
    obtain ⟨_,_,rfl⟩ := presents q
    rfl
  map_mul' := by
    intro p q
    obtain ⟨_,_,rfl⟩ := presents p
    obtain ⟨_,_,rfl⟩ := presents q
    rfl

def restrict (A : V →L[ℂ] U) : S →+* R where
  toFun p := ⟨p.val.compTendsto A (backward A),by
    obtain ⟨f,h,hf⟩ := p.property
    rw [←hf]
    exact ⟨_,small h A,rfl⟩⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' := by
    intro p q
    obtain ⟨_,_,rfl⟩ := presentsLarge p
    obtain ⟨_,_,rfl⟩ := presentsLarge q
    rfl
  map_mul' := by
    intro p q
    obtain ⟨_,_,rfl⟩ := presentsLarge p
    obtain ⟨_,_,rfl⟩ := presentsLarge q
    rfl


def first : U →L[ℂ] V := ContinuousLinearMap.fst ℂ V V
def second : U →L[ℂ] V := ContinuousLinearMap.snd ℂ V V
def includeFirst : V →L[ℂ] U := ContinuousLinearMap.inl ℂ V V

scoped instance : Algebra R S := (transport first).toAlgebra

def forget : S →ₐ[R] R where
  toRingHom := restrict includeFirst
  commutes' := by
    intro x
    obtain ⟨_,_,rfl⟩ := presents x
    rfl

theorem test (x : R) : forget (transport first x) = x := by
  obtain ⟨_,_,rfl⟩ := presents x
  rfl

def extra (i : KSGerm.I) : S := transport second (X i)

theorem forgetExtra (i : KSGerm.I) : forget (extra i) = 0 := rfl

def F : S × S := (extra 2,extra 3)
def G : S × S := (extra 0,extra 1)

theorem actualF : F.1.val = (fun x : U => x.2 2) ∧ F.2.val = (fun x : U => x.2 3) :=
  ⟨rfl,rfl⟩

theorem actualG : G.1.val = (fun x : U => x.2 0) ∧ G.2.val = (fun x : U => x.2 1) :=
  ⟨rfl,rfl⟩

end
end KSAmbient