import SwSpans

namespace ScaleWords

variable {K A : Type} [Field K] [Ring A] [Algebra K A]
variable {P Q F : Submodule K A} {x y z : A} {n : ℕ}

def orbit (P Q : Submodule K A) :=
  Submodule.span K {z : A | ∃ x y, Via P x ∧ Via Q y ∧ z=x*y}

theorem pairs [CharZero K] (p : Lie P) (q : Lie Q)
    (e : ∀ x ∈ P, ∀ y ∈ Q, ∀ i j : ℕ, x^i*y^j ∈ F)
    (v : z ∈ orbit P Q) : z ∈ F := by
  apply Submodule.mem_span.mp v
  rintro a ⟨x,y,h,k,rfl⟩
  obtain ⟨_,hx⟩ := pbw p h
  obtain ⟨_,hy⟩ := pbw q k
  change x ∈ F.comap (LinearMap.mulRight K y)
  apply Submodule.mem_span.mp hx
  rintro d ⟨u,hu,i,_,rfl⟩
  change y ∈ F.comap (LinearMap.mulLeft K (u^i))
  apply Submodule.mem_span.mp hy
  rintro d ⟨w,hw,j,_,rfl⟩
  exact e u hu w hw i j

end ScaleWords
