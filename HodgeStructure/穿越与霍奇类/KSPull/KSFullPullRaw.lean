import KSFullPullConnection

namespace KSPull
open KSSeed KSChern KSClifford KSTorus KSSmooth
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

def halfAt (A : Forms (Fin 2)) (u v w r : KSChern.V) (t : T KSFull.C) :=
  read₄ (curv (KSChern.normalized A) t) u v w r

theorem fromHalf {A : Forms (Fin 2)} {G : Deck (Fin 2)} (a : Descends G A)
    (x u v w r : KSChern.V) :
    halfAt A u v w r (proj x) = normalization^2*KSChern.half A x u v w r := by
  rw [halfAt,normRead,a.projection,KSChern.fullRead a.smoothness a.metric]

theorem readable {A : Forms (Fin 2)} {G : Deck (Fin 2)} (a : Descends G A)
    (u v w r : KSChern.V) : Continuous (halfAt A u v w r) := by
  have z := (localProj (N:=KSFull.C)).isOpenMap.isQuotientMap localProj.continuous KSTorus.lift
  refine z.continuous_iff.mpr ?_
  change Continuous (fun x => halfAt A u v w r (proj x))
  simp only [fromHalf a]
  exact continuous_const.mul (continuousHalf a.smoothness _ _ _ _)

theorem traceDiag (a b : ℂ) : (diag a b).trace = a+b := by
  simp [diag,Matrix.trace,Fin.sum_univ_two]

theorem pairIntegral (a b p q : ℤ) :
    normalization^2 * KSChern.pair
      (diag (-KSDegree.c*p*a) (-KSDegree.c*q*a))
      (diag (-KSDegree.c*p*b) (-KSDegree.c*q*b)) =
        ((p:ℝ)^2+(q:ℝ)^2)*a*b := by
  rw [KSChern.pair,tauAt,diagProd,traceDiag,normalization]
  simp [KSDegree.c,Complex.mul_re,Complex.mul_im]
  field_simp [Real.pi_ne_zero]
  ring

def pfLabel (L : LatticeMap) (a b c d : Period) :=
  let D := (KSDegree.detLine L).D
  D a b * D c d - D a c * D b d + D a d * D b c

variable (M : Map) (L : LatticeMap) (p q : ℤ)

theorem onGrid (x : KSChern.V) (a b c d : KSFull.C → ℤ) :
    normalization^2 * KSChern.half (baseConn M L p q) x
      (lattice a) (lattice b) (lattice c) (lattice d) =
    ((p:ℝ)^2+(q:ℝ)^2)*pfLabel L (M.labels a) (M.labels b) (M.labels c) (M.labels d) := by
  simp only [KSChern.half,splitField,M.base,latticeCurvature,mul_add,mul_sub,pairIntegral]
  unfold pfLabel
  push_cast
  ring

end
end KSPull