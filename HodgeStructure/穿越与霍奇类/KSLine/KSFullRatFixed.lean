import KSFullRatIntegral

namespace KSGram
open KSFull KSClifford KSTorus
open scoped Matrix
noncomputable section

def atPoint (P : M32) (X : M ℝ) : Prop :=
  Xᵀ = -X ∧ P.J * X * P.Jᵀ = X

theorem atPoint.add (P : M32) (X Y : M ℝ) (x : atPoint P X) (y : atPoint P Y) :
    atPoint P (X+Y) :=
  ⟨by rw [Matrix.transpose_add,x.1,y.1,neg_add],
   by rw [mul_add,add_mul,x.2,y.2]⟩

theorem atPoint.scale (P : M32) : homogeneous (atPoint P) :=
  fun _ x _ => ⟨by rw [Matrix.transpose_smul,x.1,smul_neg],
    by rw [mul_smul_comm,smul_mul_assoc,x.2]⟩

theorem liftable.add (P : M32) (X Y : M ℝ) (x : liftable (atPoint P) X)
    (y : liftable (atPoint P) Y) : liftable (atPoint P) (X+Y) :=
  ⟨x.1.add y.1,atPoint.add P _ _ x.2 y.2⟩

theorem atPoint.type {P : M32} {X : M ℝ} (h : atPoint P X) : Pure₂ (CX P.J) (CX X) := by
  have e := (invariantIff P.complex).mpr h.2
  have k : System.D₂ (CX P.J) (CX X) = 0 := by
    rw [System.D₂,show (CX P.J)ᵀ = CX (P.Jᵀ) from rfl,←map_mul,←map_mul,←map_add]
    exact (congrArg CX e).trans (map_zero _)
  exact fun _ _ _ _ hu hv => read₂_invariant k hu hv

theorem fixed.atPoint {U : Submodule ℝ V6} {X : M ℝ} (h : fixed U X)
    {x y : VR} (f : (fibre ℝ).orthonormal x y) (a : x 0 = 0) (b : y 0 = 0)
    (i : tail6 x ∈ U) (j : tail6 y ∈ U) : KSGram.atPoint (endMark x y f) X :=
  ⟨h.1,(invariantIff (endMark x y f).complex).mp (h.2 _ _ a b i j f)⟩

theorem over.atPoint {U : Submodule ℝ V6} {X : M ℝ} (h : over U X)
    {x y : VR} (f : (fibre ℝ).orthonormal x y)
    (i : tail6 x ∈ U) (j : tail6 y ∈ U) : KSGram.atPoint (endMark x y f) X :=
  ⟨h.1,(invariantIff (endMark x y f).complex).mp (h.2 _ _ i j f)⟩

theorem productBound {P : M32} (a : signed (atPoint P)) :
    zL ℝ ∈ products (liftable (atPoint P)) := by
  rw [productsEq (liftable.add P)]
  exact bySquares.span a

end
end KSGram
