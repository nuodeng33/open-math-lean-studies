import KSFullFiltered

namespace KSTower
open Finset

variable {ι R : Type*} [Ring R]

/-- Endomorphisms of an actual direct sum act on one ambient object.
Each correction is projected back to the prescribed source and target. -/
structure Corners (D : Pair R) (ι : Type*) where
  p : ι → R
  degree : ∀ i, p i ∈ D.zero
  de : ∀ i, D.d (p i) = 0
  delta : ∀ i, D.δ (p i) = 0
  idem : ∀ i, p i * p i = p i
  orth : ∀ i j, i ≠ j → p i * p j = 0

namespace Corners
variable {D : Pair R} (C : Corners D ι)

def cut : Matrix ι ι R →+ Matrix ι ι R where
  toFun A := Matrix.of fun i j => C.p i * (A i j * C.p j)
  map_zero' := by ext i j; simp
  map_add' := by intro A B; ext i j; simp [add_mul,mul_add]

def supported (A : Matrix ι ι R) := C.cut A = A

theorem atCut (A : Matrix ι ι R) (i j : ι) :
    C.cut A i j = C.p i * (A i j * C.p j) := rfl

theorem always (A : Matrix ι ι R) : C.supported (C.cut A) := by
  ext i j
  rw [atCut,atCut,mul_assoc (C.p i),←mul_assoc (C.p i),C.idem,
    mul_assoc (A i j),C.idem]

theorem left {A : Matrix ι ι R} (ha : C.supported A) (i j : ι) :
    C.p i * A i j = A i j := by
  unfold supported at ha
  rw [←ha,atCut,←mul_assoc,C.idem]

theorem right {A : Matrix ι ι R} (ha : C.supported A) (i j : ι) :
    A i j * C.p j = A i j := by
  unfold supported at ha
  rw [←ha,atCut,mul_assoc,mul_assoc,C.idem]

theorem orderCut {A : Matrix ι ι R} {ℓ : ι → ℕ} {k : ℕ}
    (h : order ℓ k A) : order ℓ k (C.cut A) := by
  intro i j hij
  rw [atCut,h _ _ hij,zero_mul,mul_zero]

theorem weightCut {A : Matrix ι ι R} {ℓ : ι → ℕ} {k : ℕ}
    (h : weight ℓ k A) : weight ℓ k (C.cut A) := by
  intro i j hij
  rw [atCut,h _ _ hij,zero_mul,mul_zero]

variable [Fintype ι] [DecidableEq ι]

theorem cutZero {A : Matrix ι ι R} (ha : A ∈ (D.blocks ι).zero) :
    C.cut A ∈ (D.blocks ι).zero :=
  fun i j => D.zeroProduct (C.degree i) (D.zeroProduct (ha i j) (C.degree j))

theorem cut_d {A : Matrix ι ι R} (ha : A ∈ (D.blocks ι).zero ∨ A ∈ (D.blocks ι).one) :
    (D.blocks ι).d (C.cut A) = C.cut ((D.blocks ι).d A) := by
  ext i j
  rw [Pair.block_d,atCut,atCut,Pair.block_d,D.dEven (C.degree i),C.de,zero_mul,zero_add]
  rcases ha with hz|ho
  · rw [D.dEven (hz i j),C.de,mul_zero,add_zero]
  · rw [D.dOdd (ho i j),C.de,mul_zero,sub_zero]

theorem cut_delta {A : Matrix ι ι R} (ha : A ∈ (D.blocks ι).zero ∨ A ∈ (D.blocks ι).one) :
    (D.blocks ι).δ (C.cut A) = C.cut ((D.blocks ι).δ A) := by
  ext i j
  rw [Pair.block_δ,atCut,atCut,Pair.block_δ,D.δEven (C.degree i),C.delta,zero_mul,zero_add]
  rcases ha with hz|ho
  · rw [D.δEven (hz i j),C.delta,mul_zero,add_zero]
  · rw [D.δOdd (ho i j),C.delta,mul_zero,sub_zero]

theorem cut_dd {A : Matrix ι ι R} (ha : A ∈ (D.blocks ι).zero) :
    (D.blocks ι).d ((D.blocks ι).δ (C.cut A)) =
        C.cut ((D.blocks ι).d ((D.blocks ι).δ A)) := by
  rw [C.cut_delta (Or.inl ha),C.cut_d (Or.inr ((D.blocks ι).δ₀ ha))]

end Corners
end KSTower
