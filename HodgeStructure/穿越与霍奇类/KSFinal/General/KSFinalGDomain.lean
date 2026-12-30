import KSFinalGRecovery

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

variable {I A : Type} [CommRing A] [Algebra ℚ A]

/-- An allowed tuple of coordinates has a value at each sample.
    Its values determine it. Division is required only when the
    denominator is nonzero at every sample. -/
structure Domain (I A : Type) [CommRing A] [Algebra ℚ A] where
  val : I → A →ₐ[ℚ] ℝ
  detect : ∀ z : A, (∀ i, val i z = 0) → z=0
  invert : ∀ z : A, (∀ i, val i z ≠ 0) → ∃ u : A, ∀ i, val i u = (val i z)⁻¹

namespace Domain

theorem invert_of_finite [FiniteDimensional ℚ A]
    (val : I → A →ₐ[ℚ] ℝ) (h : ∀ z : A, (∀ i, val i z=0) → z=0)
    (z : A) (hn : ∀ i, val i z ≠ 0) : ∃ u : A, ∀ i, val i u = (val i z)⁻¹ := by
  let L := LinearMap.mulLeft ℚ z
  have hi : Function.Injective L := by
    intro u v he
    change z*u=z*v at he
    apply sub_eq_zero.mp
    apply h
    intro i
    have hm := congrArg (val i) he
    rw [map_mul,map_mul] at hm
    rw [map_sub,sub_eq_zero]
    exact mul_left_cancel₀ (hn i) hm
  obtain ⟨u,hu⟩ := (LinearMap.injective_iff_surjective.mp hi) 1
  change z*u=1 at hu
  refine ⟨u,fun i => ?_⟩
  have hh := congrArg (val i) hu
  rw [map_mul,map_one] at hh
  exact mul_left_cancel₀ (hn i) (hh.trans (mul_inv_cancel₀ (hn i)).symm)

def jointMap (B : Subalgebra ℚ (I → ℝ)) (i : I) : B →ₐ[ℚ] ℝ :=
  (Pi.evalAlgHom ℚ (fun _ : I => ℝ) i).comp B.val

theorem joint_detect (B : Subalgebra ℚ (I → ℝ)) (z : B) (hz : ∀ i, jointMap B i z=0) :
    z=0 := by
  apply Subtype.ext
  funext i
  exact hz i

def tied (B : Subalgebra ℚ (I → ℝ)) [FiniteDimensional ℚ B] : Domain I B where
  val := jointMap B
  detect := joint_detect B
  invert := invert_of_finite _ (joint_detect B)

abbrev Bundle (K : I → IntermediateField ℚ ℝ) := ∀ i, K i

def separate (K : I → IntermediateField ℚ ℝ) : Domain I (Bundle K) where
  val i := (K i).val.comp (Pi.evalAlgHom ℚ (fun j => K j) i)
  detect z h := by
    funext i
    apply Subtype.ext
    exact h i
  invert z _ := by
    refine ⟨fun i => (z i)⁻¹,fun i => ?_⟩
    rfl

theorem nontrivial [Nonempty I] (D : Domain I A) : Nontrivial A := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨0,1,fun h => ?_⟩
  have he := congrArg (D.val i) h
  rw [map_zero,map_one] at he
  exact zero_ne_one he

end Domain

namespace Shape
variable (s : Shape m r)

def dot (x y : Axis m r → ℝ) := ∑ i, x i * y i * s.w i

def legal (x y : Axis m r → ℝ) : Prop :=
  s.dot x x = 1 ∧ s.dot y y = 1 ∧ s.dot x y = 0

def liftQ {J : Type} (X : Matrix J J ℚ) : Matrix J J ℝ := X.map (Rat.castHom ℝ)

theorem liftQ_val {J : Type} (X : Matrix J J ℚ) (i j : J) :
    liftQ X i j = (X i j:ℝ) := rfl

/-- The matrix of z ↦ (y,z)x-(x,z)y in the standard representation. -/
def turn (x y : Axis m r → ℝ) : Mat m r ℝ :=
  ∑ i, ∑ j, (x i*y j) • liftQ (s.rot i j)

theorem dot_scaled (x y : Axis m r → ℝ) (u v : ℝ) :
    s.dot (u • x) (v • y)=u*v*s.dot x y := by
  rw [dot,dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,smul_eq_mul]
  ring

theorem turn_scaled (x y : Axis m r → ℝ) (u v : ℝ) :
    s.turn (u • x) (v • y) = (u*v) • s.turn x y := by
  simp only [turn,Pi.smul_apply,smul_eq_mul,Finset.smul_sum,smul_smul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_mul_mul_comm u (x i) v]

end Shape

structure Frames (s : Shape m r) (D : Domain I A) where
  x : Axis m r → A
  y : Axis m r → A
  valid : ∀ i, s.legal (fun j => D.val i (x j)) (fun j => D.val i (y j))

namespace Frames
variable {s : Shape m r} {D : Domain I A} (F : Frames s D)

def X (i : I) : Axis m r → ℝ := fun j => D.val i (F.x j)
def Y (i : I) : Axis m r → ℝ := fun j => D.val i (F.y j)

theorem legal (i : I) : s.legal (F.X i) (F.Y i) := F.valid i

end Frames

end Standard
end
end KSFinal
