import KSFullPullIntegrable

namespace KSPull
open KSSeed KSChern KSClifford KSTorus KSSmooth
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

def J := KSFull.base ℝ (KSFull.rational (KSFull.signedMat NineTable.complexUnit))

def index (a : Fin 8) (b : Fin 4) : KSFull.C := ⟨4*a.val+b.val,by omega⟩

def group (a : Fin 8) := axis (index a 0) (index a 1) (index a 2) (index a 3)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
theorem axes : ∀ a : Fin 8, ∀ i : KSFull.C,
    KSFull.mat NineTable.complexUnit i (index a 0) = -unitCoord i (index a 1) ∧
    KSFull.mat NineTable.complexUnit i (index a 1) = unitCoord i (index a 0) ∧
    KSFull.mat NineTable.complexUnit i (index a 2) = -unitCoord i (index a 3) ∧
    KSFull.mat NineTable.complexUnit i (index a 3) = unitCoord i (index a 2) :=
  by decide +kernel

theorem jeAt (i j : KSFull.C) :
    Je J i j = (KSFull.mat NineTable.complexUnit i j : ℝ) := by
  rw [Je,e,Matrix.mulVec_single_one,Matrix.col_apply,Matrix.transpose_apply]
  simp [J,KSFull.change_apply,KSFull.rational_apply,KSFull.signedMat]

theorem blockRespects (a : Fin 8) : respects (group a) J := by
  intro i
  obtain ⟨r,s,t,u⟩ := axes a i
  let j := index a
  suffices h : ∀ b : Fin 4, e i (j b) = (unitCoord i (j b) : ℝ) by
    change ((Je J i (j 0):ℂ)+Je J i (j 1)*Complex.I,
      (Je J i (j 2):ℂ)+Je J i (j 3)*Complex.I) =
      Complex.I • ((e i (j 0):ℂ)+e i (j 1)*Complex.I,
        (e i (j 2):ℂ)+e i (j 3)*Complex.I)
    simp only [h,j,jeAt,r,s,t,u]
    apply Prod.ext <;> apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
  intro b
  rw [←KSChern.standard]
  rfl

theorem addRespects (M N : Map) (a : respects M J) (b : respects N J) :
    respects (sum M N) J := by
  intro i
  simp [sum,a i,b i,smul_add]

theorem scaleRespects (M : Map) (r : ℤ) (a : respects M J) :
    respects (scale r M) J := by
  intro i
  change (r:ℝ) • M.π (Je J i) = Complex.I • (r:ℝ) • M.π (e i)
  rw [a i]
  exact smul_comm _ _ _

def word : List (ℤ × Fin 8) → Map
  | [] => scale 0 (group 0)
  | x::l => sum (scale x.1 (group x.2)) (word l)

theorem wordRespects (w : List (ℤ × Fin 8)) : respects (word w) J := by
  induction w with
  | nil => exact scaleRespects _ _ (blockRespects _)
  | cons x t h => exact addRespects _ _ (scaleRespects _ _ (blockRespects _)) h

theorem rowTheorem (w : List (ℤ × Fin 8)) (j : Bool) :
    let M := word w
    let m := lifted (mid j)
    let E := moved M m (trueModel m)
    (bar E.smoothness J * bar E.smoothness J = 0) ∧
    (∀ t i, KSFull.antiPart J (KSChern.normalized (trueConn M m) t i) = 0) ∧
    (∀ a b c d, evaluated (trueConn M m) a b c d / 2 =
       pfLabel (mid j) (M.labels a) (M.labels b) (M.labels c) (M.labels d)*4) :=
  ⟨square _ (lifted (mid j)) J (wordRespects w), typeOne _ (lifted (mid j)) J (wordRespects w),rows _ _⟩

theorem examples (j : Bool) :
    let M := group 0
    let m := lifted (mid j)
    let E := moved M m (trueModel m)
    (bar E.smoothness J * bar E.smoothness J = 0) ∧
    (∀ t i, KSFull.antiPart J (KSChern.normalized (trueConn M m) t i) = 0) ∧
    evaluated (trueConn M m) (unitCoord 0) (unitCoord 1) (unitCoord 2) (unitCoord 3) / 2 = -8 :=
  ⟨square _ (lifted (mid j)) J (blockRespects _),typeOne _ (lifted (mid j)) J (blockRespects _),(blockClass j).2⟩

end
end KSPull