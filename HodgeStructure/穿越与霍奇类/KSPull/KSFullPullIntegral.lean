import KSFullPullRaw

namespace KSPull
open KSSeed KSChern KSClifford KSTorus KSSmooth MeasureTheory
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {T : Period → Pair → R2} {g : Pair → R2} {L : LatticeMap} {p q : ℤ}

def evaluated (A : Forms (Fin 2)) (a b c d : KSFull.C → ℤ) :=
  ∫ t, halfAt A (lattice a) (lattice b) (lattice c) (lattice d) t ∂haar KSFull.C

theorem actualRead (M : Map) (m : Change T g L p q) (a b c d : KSFull.C → ℤ) :
    evaluated (trueConn M m) a b c d =
      ((p:ℝ)^2+(q:ℝ)^2)*pfLabel L (M.labels a) (M.labels b) (M.labels c) (M.labels d) := by
  have e := moved M m (trueModel m)
  let f : C(KSTorus.T KSFull.C,ℝ) :=
    ⟨halfAt (trueConn M m) (lattice a) (lattice b) (lattice c) (lattice d),readable e _ _ _ _⟩
  obtain ⟨w,hw,hp,t⟩ := compare M m
  apply integralExact f w hw hp ![a,b,c,d]
  intro x
  rw [t]
  change _ - halfAt (baseConn M L p q) (lattice a) (lattice b) (lattice c) (lattice d) (proj x) =
    _ - _
  rw [fromHalf (A:=baseConn M L p q) (moved M m (zeroModel L p q)),onGrid]
  rfl

theorem originalRead (M : Map) (j : Bool) (a b c d : KSFull.C → ℤ)
    (x : M.labels a = KSDegree.X) (i : M.labels b = KSDegree.XI)
    (y : M.labels c = KSDegree.Y) (t : M.labels d = KSDegree.YI) :
    evaluated (trueConn M (original (before j))) a b c d = -1 := by
  rw [actualRead,x,i,y,t]
  have h := (KSDegree.top j).1
  change pfLabel (before j) KSDegree.X KSDegree.XI KSDegree.Y KSDegree.YI = -1 at h
  rw [h]
  norm_num

theorem twiceClass (j : Bool) : 4*pfLabel (mid j) KSDegree.X KSDegree.XI KSDegree.Y KSDegree.YI = -8 := by
  have h := (KSDegree.top j).2.1
  simp only [KSDegree.pf,KSDegree.upper,KSDegree.Line.dx,KSDegree.Line.dy,
    KSDegree.Line.productD] at h
  unfold pfLabel
  linear_combination h

theorem liftedRead (M : Map) (j : Bool) (a b c d : KSFull.C → ℤ)
    (x : M.labels a = KSDegree.X) (i : M.labels b = KSDegree.XI)
    (y : M.labels c = KSDegree.Y) (t : M.labels d = KSDegree.YI) :
    evaluated (trueConn M (lifted (mid j))) a b c d / 2 = -8 := by
  rw [actualRead,x,i,y,t]
  have h := twiceClass j
  have m : (4:ℝ) * pfLabel (mid j) KSDegree.X KSDegree.XI KSDegree.Y KSDegree.YI = -8 := by
    exact_mod_cast h
  push_cast
  linear_combination m

end
end KSPull