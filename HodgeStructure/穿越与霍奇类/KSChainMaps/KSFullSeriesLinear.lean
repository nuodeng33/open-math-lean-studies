import KSFullCapDifferential

namespace KSSeries
open KSUnary KSBar KSCap Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ)
variable {M N P : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]

variable (A : KSBar.Complex M) (B : KSBar.Complex N) (C : KSBar.Complex P)

open KSDg (neg)

abbrev Entry (M N : Type) [AddCommGroup M] [AddCommGroup N] := Word → M →+ N
abbrev Array (M N : Type) [AddCommGroup M] [AddCommGroup N] := ℕ → Entry M N

theorem fullAt (p : ℕ) (F : Entry M N) (t : Basis) (x : M) :
    cap A p F (Finsupp.single t x) = KSCap.read A p F t.1 (KSBar.read t) x :=
  Finsupp.liftAddHom_apply_single _ _ _

def op (p : ℕ) : Entry M N →+ (KSBar.Group M →+ KSBar.Group N) where
  toFun F := cap A p F
  map_zero' := by
    apply Finsupp.addHom_ext
    intro t x
    rw [fullAt]
    simp [KSCap.read]
  map_add' F G := by
    apply Finsupp.addHom_ext
    intro t x
    rw [fullAt,AddMonoidHom.add_apply,fullAt,fullAt]
    unfold KSCap.read
    split <;> simp [map_add,smul_add]

def total (k : ℕ) (F : Array M N) :=
  ∑ i ∈ range k, op A i (F i)

theorem totalZero (k : ℕ) : total A k (0 : Array M N) = 0 := by simp [total]

theorem totalAdd (k : ℕ) (F G : Array M N) :
    total A k (F+G) = total A k F + total A k G := by
  simp [total,map_add,sum_add_distrib]

theorem totalSub (k : ℕ) (F G : Array M N) :
    total A k (F-G) = total A k F - total A k G := by
  simp [total,map_sub,sum_sub_distrib]

theorem evaluated (k : ℕ) (F : Array M N) (x : KSBar.Group M) :
    total A k F x = ∑ p ∈ range k, cap A p (F p) x := by
  rw [total,AddMonoidHom.finsetSum_apply]
  rfl

end
end KSSeries