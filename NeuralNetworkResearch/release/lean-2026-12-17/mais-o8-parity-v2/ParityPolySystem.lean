import ParityWidthArea
import Mathlib.MeasureTheory.Function.Jacobian

/-! Finite projective transfer on a compact planar box. The data are
only one block of branches: a finite weak-guard partition with null overlap,
convex image preservation, and local expansion/distortion bounds. No
statement on any iterate, area gap, or invariant measure is assumed. -/
noncomputable section
namespace MAIS.CoinLine.Parity.PolySize
open MeasureTheory Set Filter Finset Metric Real
open scoped ENNReal Classical Topology

structure System (ι : Type) [Fintype ι] where
  box : Set Point
  compact : IsCompact box
  convex : Convex ℝ box
  cell : ι → Set Point
  inside : ∀ i, cell i ⊆ box
  closed : ∀ i, IsClosed (cell i)
  polygon : ∀ i, Convex ℝ (cell i)
  unique : ∀ᵐ x : Point ∂volume, ∀ i j, x ∈ cell i → x ∈ cell j → i = j
  F : ι → Point → Point
  G : ι → Point → Point
  D : ι → Point → Point →L[ℝ] Point
  J : ι → Point → ℝ
  into : ∀ i, MapsTo (F i) (cell i) box
  smooth : ∀ i, ContinuousOn (F i) (cell i)
  image : ∀ i A, A ⊆ cell i → Convex ℝ A → Convex ℝ (F i '' A)
  undo : ∀ i, LeftInvOn (G i) (F i) (cell i)
  deriv : ∀ i, ∀ y ∈ F i '' (cell i), HasFDerivAt (G i) (D i y) y
  jac : ∀ i, ∀ y ∈ F i '' (cell i), J i y = |(D i y).det|
  jcont : ∀ i, ContinuousOn (J i) (F i '' (cell i))

structure Bounds {ι : Type} [Fintype ι] (S : System ι) where
  ρ : ℝ
  N : ℝ
  L : ℝ
  B : ℝ
  K : ℝ
  radius : ℝ
  ρpos : 0 < ρ
  Nnn : 0 ≤ N
  Lnn : 0 ≤ L
  Bnn : 0 ≤ B
  Knn : 0 ≤ K
  rad : fits radius S.box
  count : localCount S.cell ρ N
  lip : ∀ i, ∀ x ∈ S.cell i, ∀ y ∈ S.cell i, dist (S.F i x) (S.F i y) ≤ L*dist x y
  jac_hi : ∀ i, ∀ y ∈ S.F i '' S.cell i, S.J i y ≤ B
  distort : ∀ i, ∀ x ∈ S.cell i, ∀ y ∈ S.cell i,
    S.J i (S.F i x) * exp (K*dist x y) ≤
      exp (K*dist (S.F i x) (S.F i y)) * S.J i (S.F i y)
  small : B * (2*L) * N ≤ 1/2

variable {ι : Type} [Fintype ι] {S : System ι} {H : Bounds S}

structure Piece (H : Bounds S) where
  face : Set Point
  compact : IsCompact face
  convex : Convex ℝ face
  inside : face ⊆ S.box
  f : Point → ℝ
  cont : ContinuousOn f face
  nn : ∀ x ∈ face, 0 ≤ f x
  control : ∀ x ∈ face, ∀ y ∈ face, f x ≤ exp (H.K * dist x y) * f y

def start (H : Bounds S) : Piece H where
  face := S.box
  compact := S.compact
  convex := S.convex
  inside := Subset.rfl
  f := fun _ => 1
  cont := continuousOn_const
  nn := fun _ _ => zero_le_one
  control := by
    intro x _ y _
    rw [mul_one,one_le_exp_iff]
    exact mul_nonneg H.Knn dist_nonneg

variable (P : Piece H)

def pieceImage (i : ι) := S.F i '' (P.face ∩ S.cell i)

theorem image_sub (i : ι) : pieceImage P i ⊆ S.F i '' S.cell i :=
  Set.image_mono inter_subset_right

theorem compact_image (i : ι) : IsCompact (pieceImage P i) :=
  (P.compact.inter_right (S.closed i)).image_of_continuousOn ((S.smooth i).mono inter_subset_right)

theorem jac_nn {i : ι} {y : Point} (hy : y ∈ S.F i '' S.cell i) : 0 ≤ S.J i y := by
  rw [S.jac i y hy]; exact abs_nonneg _

def step (i : ι) : Piece H where
  face := pieceImage P i
  compact := compact_image P i
  convex := S.image i _ inter_subset_right (P.convex.inter (S.polygon i))
  inside := by rintro _ ⟨x,hx,rfl⟩; exact S.into i hx.2
  f := fun y => S.J i y * P.f (S.G i y)
  cont := by
    apply ((S.jcont i).mono (image_sub P i)).mul
    apply P.cont.comp
    · exact fun _ hy => (S.deriv i _ (image_sub P i hy)).continuousAt.continuousWithinAt
    · rintro _ ⟨x,hx,rfl⟩
      rw [S.undo i hx.2]; exact hx.1
  nn := by
    rintro _ ⟨x,hx,rfl⟩
    rw [S.undo i hx.2]
    exact mul_nonneg (jac_nn (mem_image_of_mem _ hx.2)) (P.nn _ hx.1)
  control := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [S.undo i hx.2,S.undo i hy.2]
    calc
      _ ≤ S.J i (S.F i x) * (exp (H.K*dist x y)*P.f y) :=
        mul_le_mul_of_nonneg_left (P.control _ hx.1 _ hy.1)
          (jac_nn (mem_image_of_mem _ hx.2))
      _ = _ * P.f y := (mul_assoc _ _ _).symm
      _ ≤ _ := by
        rw [←mul_assoc]
        exact mul_le_mul_of_nonneg_right (H.distort i _ hx.2 _ hy.2) (P.nn _ hy.1)

end MAIS.CoinLine.Parity.PolySize
