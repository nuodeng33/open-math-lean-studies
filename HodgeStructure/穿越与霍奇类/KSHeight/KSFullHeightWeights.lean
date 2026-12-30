import KSFullHeightRows

namespace KSHeight
open KSSeed KSOuter KSDegree Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter.Atlas
variable {I B : Type*} [Fintype B]

def induced (L : Multiplier B) (t : Ambient B) (c : B → ℤ) : Line where
  F a z := L.value (raise c a) (Data.tracePoint t c z)
  unit _ _ := L.nonzero _ _
  cont a := (L.entire _).continuous.comp
    (continuous_const.add (KSOuter.column c).continuous)
  add a b z := by rw [map_add,L.product,Data.tracePeriod]

def flat (L : Multiplier B) : Prop := ∀ t c, test (induced L t c) = 0

theorem character (L : Multiplier B) (h : ∀ a x y, L.value a x = L.value a y) :
    flat L := by
  intro t c
  let M := induced L t c
  let g := fun a (_ : Pair) => Complex.log (M.F a 0)
  have p (a : Period) (z : Pair) : Complex.exp (g a z) = M.F a z :=
    (Complex.exp_log (M.unit a 0)).trans (h _ _ _)
  apply Line.cancelD
  change KSDegree.c*(M.D real imag:ℂ) = _
  rw [←M.direction _ _ (continuous_const (y:=Complex.log (M.F real 0)))
      (continuous_const (y:=Complex.log (M.F imag 0))) (p _) (p _) 0]
  simp [Line.cross]

theorem flatTrivial : flat (Atlas.trivial (B:=B)) := character _ (fun _ _ _ => rfl)

namespace Data
variable [Fintype I] (D : Data I B) (L : Multiplier B)

def layer (t : Ambient B) (c : B → ℤ) (u : Bits I) :=
  (induced L t c).product (pack (D.traceLine c t u))

def score (t : Ambient B) (c : B → ℤ) :=
  test (induced L t c) + 2*D.mass c

theorem levelUpper (t : Ambient B) (c : B → ℤ) (u : Bits I) :
    test (D.layer L t c u) ≤ D.score L t c := by
  rw [layer,test,Line.productD,score]
  exact add_le_add le_rfl (D.upper t c u)

theorem levelRoot (t : Ambient B) (c : B → ℤ) :
    test (D.layer L t c (origin D.dual)) = D.score L t c := by
  rw [layer,test,Line.productD,score,←D.maximal t c]
  rfl

theorem value (t : Ambient B) (c : B → ℤ) (u : Bits I) (a : Period) (z : Pair) :
    total D.slots L (raise c a) (tracePoint t c z) u u = (D.layer L t c u).F a z := by
  rw [total,Matrix.smul_apply,smul_eq_mul,D.diagonalTensor]
  rfl

omit [Fintype B] in
theorem rootLe (b : I → Bool) (v : Bits I) :
    (support b (origin b)).card ≤ (support b v).card := by simp [root]

theorem band (u v : Bits I) (a : KSOuter.Lattice B) (z : Ambient B)
    (h : (support D.dual v).card ≤ (support D.dual u).card) (d : v ≠ u) :
    total D.slots L a z u v = 0 := by
  have p : transition D.slots a z u v = 0 := by
    by_contra e
    apply d
    symm
    exact triangular (L:=fun i => mid (D.seed i)) (a:=fun i => (D.slots i).row a)
      (x:=fun i => (D.slots i).value z) (b:=D.dual) e h
  rw [total,Matrix.smul_apply,p,smul_zero]

end Data

end
end KSHeight