import KSFullSpecializeFamily

namespace KSSpecialize
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period displacement)
open KSRegular (FiniteAt)
variable {I J : Type}

variable {A B : Type} [CommRing A] [CommRing B]

theorem oneMap (r : A →+* B) (f : A × A) (x : Box A) :
    (fun i => r (D f x i))=D (r f.1,r f.2) (fun i => r (x i)) := by
  funext i
  fin_cases i <;> simp [D,smul_eq_mul]

theorem twoMap (r : A →+* B) (f g : A × A) (x : Both A) :
    (fun i l => r (product f g x i l))=
      product (r f.1,r f.2) (r g.1,r g.2) (fun i l => r (x i l)) := by
  funext i l
  fin_cases i <;> fin_cases l <;> simp [product,D,smul_eq_mul] <;>
    simp [Matrix.vecHead,Matrix.vecTail,smul_eq_mul]

def parameters (p : V) (b : Bool) (v : J → Period) : Family J × Family J :=
  (⟨_,translated p (KSUnary.first b) (fun j => (v j).1)⟩,
   ⟨_,translated p (KSUnary.second b) (fun j => (v j).2)⟩)

theorem parameter (p : V) (b : Bool) (v : J → Period) (z : V) (j : J) :
    (read z j (parameters p b v).1,read z j (parameters p b v).2) =
      KSSingle.coords b (z+p) - displacement (v j) :=
  KSUniform.value p b v j z

theorem scalar (p : V) (b : Bool) (v : J → Period) :
    (germs J (parameters p b v).1,germs J (parameters p b v).2)=pair p b v := rfl

end
end KSSpecialize