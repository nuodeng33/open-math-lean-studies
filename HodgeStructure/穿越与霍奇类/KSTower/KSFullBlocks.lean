import KSFullTwoDiff

namespace KSTower
open Finset

variable {R ι : Type*} [Ring R]

def block (ι : Type*) (U : AddSubgroup R) : AddSubgroup (Matrix ι ι R) where
  carrier := {x | ∀ i j, x i j ∈ U}
  zero_mem' := fun _ _ => U.zero_mem
  add_mem' := fun h k i j => U.add_mem (h i j) (k i j)
  neg_mem' := fun h i j => U.neg_mem (h i j)

theorem atMap (d : R →+ R) (X : Matrix ι ι R) (i j : ι) :
    d.mapMatrix X i j = d (X i j) := rfl

variable [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem evenMap (d : R →+ R) (U : AddSubgroup R)
    (h : ∀ {x}, x ∈ U → ∀ y, d (x*y) = d x*y+x*d y)
    {X : Matrix ι ι R} (hx : X ∈ block ι U) (Y : Matrix ι ι R) :
    d.mapMatrix (X*Y) = d.mapMatrix X * Y + X * d.mapMatrix Y := by
  ext i j
  simp only [atMap,Matrix.mul_apply,map_sum,Matrix.add_apply,←sum_add_distrib]
  exact sum_congr rfl fun k _ => h (hx i k) _

omit [DecidableEq ι] in
theorem oddMap (d : R →+ R) (U : AddSubgroup R)
    (h : ∀ {x}, x ∈ U → ∀ y, d (x*y) = d x*y-x*d y)
    {X : Matrix ι ι R} (hx : X ∈ block ι U) (Y : Matrix ι ι R) :
    d.mapMatrix (X*Y) = d.mapMatrix X * Y - X * d.mapMatrix Y := by
  ext i j
  simp only [atMap,Matrix.mul_apply,map_sum,Matrix.sub_apply,←sum_sub_distrib]
  exact sum_congr rfl fun k _ => h (hx i k) _

namespace Pair
variable (D : Pair R)

def blocks (ι : Type*) [Fintype ι] [DecidableEq ι] : Pair (Matrix ι ι R) where
  zero := block ι D.zero
  one := block ι D.one
  two := block ι D.two
  d := D.d.mapMatrix
  δ := D.δ.mapMatrix
  dd := by intro X; ext i j; exact D.dd (X i j)
  δδ := by intro X; ext i j; exact D.δδ (X i j)
  ant := by intro X; ext i j; exact D.ant (X i j)
  d₀ h i j := D.d₀ (h i j)
  δ₀ h i j := D.δ₀ (h i j)
  d₁ h i j := D.d₁ (h i j)
  δ₁ h i j := D.δ₁ (h i j)
  zeroProduct hx hy i j := D.zero.sum_mem (fun k _ => D.zeroProduct (hx i k) (hy k j))
  product hx hy i j := D.two.sum_mem (fun k _ => D.product (hx i k) (hy k j))
  dEven := evenMap _ _ D.dEven
  dOdd := oddMap _ _ D.dOdd
  δEven := evenMap _ _ D.δEven
  δOdd := oddMap _ _ D.δOdd
  fromD := by
    rintro Z hz h ⟨X,hx⟩
    have p (i j : ι) : ∃ a, a ∈ D.zero ∧ D.d (D.δ a) = Z i j :=
      D.fromD (hz i j) (congrFun (congrFun h i) j) ⟨X i j,congrFun (congrFun hx i) j⟩
    choose A hA e using p
    exact ⟨Matrix.of A,hA,by ext i j; exact e i j⟩
  fromDelta := by
    rintro Z hz h ⟨X,hx⟩
    have p (i j : ι) : ∃ a, a ∈ D.zero ∧ D.d (D.δ a) = Z i j :=
      D.fromDelta (hz i j) (congrFun (congrFun h i) j) ⟨X i j,congrFun (congrFun hx i) j⟩
    choose A hA e using p
    exact ⟨Matrix.of A,hA,by ext i j; exact e i j⟩

theorem block_d (X : Matrix ι ι R) (i j : ι) :
    (D.blocks ι).d X i j = D.d (X i j) := rfl

theorem block_δ (X : Matrix ι ι R) (i j : ι) :
    (D.blocks ι).δ X i j = D.δ (X i j) := rfl

end Pair
end KSTower
