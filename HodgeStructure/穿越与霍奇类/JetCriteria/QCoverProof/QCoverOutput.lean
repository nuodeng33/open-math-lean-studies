import QCoverPull

namespace QCover
namespace Data
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] (D : Data K V)

variable {I : Type*} (g : I → D.Motion)

/-- The form and the tests have the same types as the arguments of the
separate four-linear criterion. No compiled module of that criterion
is required here. -/
structure Port [CharZero K] : Prop where
  has : Nontrivial D.M
  alternating : ∀ x y, D.b y x = (-1 : K) * D.b x y
  detects : ∀ x, (∀ y, D.b x y = 0) → x = 0
  preserved : ∀ r x y, D.b (D.red (g r) x) (D.red (g r) y) = D.b x y
  expanded : ∀ F : Test K D.M,
    (∀ r u v z w, F (D.red (g r) u) (D.red (g r) v)
           (D.red (g r) z) (D.red (g r) w) = F u v z w) →
    ∃ a b c : K, ∀ u v z w, F u v z w =
      a * D.b u v * D.b z w + b * D.b u z * D.b v w + c * D.b z v * D.b u w
  span : ∀ A B C E : K, ∃ a b c d : K, ∀ x y : D.M,
      D.pencil a b c d (D.assemble (x,y)) =
        D.assemble (A • x + B • y, C • x + E • y)
  reading : ∀ x y, D.p (D.assemble (x,y)) = x
  direct : ∀ r x y, (g r).f (D.assemble (x,y)) =
        D.assemble (D.red (g r) x,D.red (g r) y)

theorem port [CharZero K] [Nontrivial V] (h : D.input g) : D.Port g where
  has := D.hasVector
  alternating := D.swapped
  detects := D.separated
  preserved r := D.isometry (g r)
  expanded := D.three g h
  span := D.fullMatrix
  reading x y := by
    change D.p ((x:V)+D.j y) = x
    rw [map_add,D.sectionP,D.crossP,add_zero]
  direct r x y := by
    change (g r).f ((x:V) + D.j y) = (g r).f x + D.j ((g r).f y)
    rw [map_add,(g r).cj]

end Data
end QCover
