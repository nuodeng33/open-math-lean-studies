import KSFullJointCutsDistinct

namespace KSJointCuts
open CategoryTheory KSVisibleProduct
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSReceipt (Tables)
open KSOuter (Vertex vertex)
open KSOuter.Atlas (levelSet Base Eight)
open KSSeed (before)
open KSIncidence (activeIndex positions)
open KSTag (lhs rhs actual Selection proper)
open KSGrid (Node)
open NineTable (Edge src dst)
open KSFixedSide (readLeft readRight)
open DerivedCategory
open scoped KSSite KSOctet KSProbe KSSlit KSRealStalk KSTag
variable (D : Tables)

open CategoryTheory.Limits
open KSOctet (space)

def signed :=
  (∀ j, forward D j) ∧ (∀ j, backward D j) ∧
  ∀ a b, cancels (src a,dst b) (dst a,dst b) (src a,src b) (dst a,src b)
    (KSActualProduct.east D a (dst b)) (KSActualProduct.west D (dst a) b)
    (KSActualProduct.west D (src a) b) (KSActualProduct.east D a (src b))

def data :=
  signed D ∧
    (∀ p q u v, Live D p q u v ↔ KSGrid.Arrow p q ∧ (u.val ∩ v.val).Nonempty) ∧
    ∀ W, proper W → closed D W → KSTag.sum W<0

theorem applies : data D :=
  ⟨⟨forwardValid D,backwardValid D,mixed D⟩,exactGraph D,negative D⟩

def internal :=
  (∀ p, ∀ u : actual p, ¬ IsZero (part p u)) ∧
  (∀ p u v, (part p u ≅ part p v) → u=v) ∧
  (∀ p u z, IsZero ((stalk z).obj (part p u)) ↔ z ∉ subset p u) ∧
  (∀ p, ∑ u, (components p).projector u=𝟙 _) ∧
  (∀ p u, (components p).projector u ≫ (components p).projector u =
    (components p).projector u) ∧
  (∀ p u v, u≠v → (components p).projector u ≫ (components p).projector v=0)

theorem splitAll : internal :=
  ⟨alive,distinct,vanishes,fun p => (components p).complete,
    fun p => (components p).idempotent,fun p => (components p).disjoint⟩

/-- Each summand is taken in the derived category of analytic modules
on the product. The strict weight test concerns the resulting graph. -/
theorem all :
    Nat.card (Σ p, actual p)=71651844 ∧
    Nat.card ((Vertex × Edge) ⊕ (Edge × Vertex))=192 ∧
    Nat.card ((Vertex × Vertex) ⊕ (Vertex × Vertex) ⊕ (Edge × Edge))=272 ∧
    internal ∧ (∃ D : Tables, data D) ∧ (∀ D : Tables, data D) := by
  obtain ⟨n,⟨E,_⟩,_⟩ := KSActualProduct.all
  exact ⟨n,by simp [Nat.card_eq_fintype_card,Vertex,Edge],
    by simp [Nat.card_eq_fintype_card,Vertex,Edge],splitAll,⟨E,applies E⟩,applies⟩

end
end KSJointCuts