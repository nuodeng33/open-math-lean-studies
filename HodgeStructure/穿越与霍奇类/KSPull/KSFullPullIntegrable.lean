import KSFullPullExample

namespace KSPull
open KSSeed KSChern KSClifford KSTorus KSSmooth
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

theorem flatSmooth : KSChern.smooth (0 : Forms (Fin 2)) :=
  fun _ => show ContDiff ℝ ∞ (fun _ => (0:R2)) from contDiff_const

theorem flatSquare (J : KSFull.M ℝ) :
    bar flatSmooth J * bar flatSmooth J = 0 := by
  apply detectsBar
  intro i j
  rw [readBar]
  apply Subtype.ext
  funext x
  have h (u v : KSChern.V) : field (0 : Forms (Fin 2)) u v x = 0 := by
    simp [field,bracket,exterior,dd]
  change field (0 : Forms (Fin 2)) (e i) (e j) x - field 0 (Je J i) (Je J j) x +
    Complex.I • (field 0 (Je J i) (e j) x + field 0 (e i) (Je J j) x) = 0
  rw [h,h,h,h,sub_self,add_zero,smul_zero,add_zero]

theorem antiZero (J : KSFull.M ℝ) (i : KSFull.C) (f : Sec (Fin 2)) (x : KSChern.V) :
    (KSChern.anti flatSmooth J i f).val x =
       dd (e i) f.val x + Complex.I • dd (Je J i) f.val x := by
  change dd (e i) f.val x + (0:R2)*f.val x + Complex.I •
    (dd (Je J i) f.val x + (0:R2)*f.val x) = _
  simp only [zero_mul,add_zero]

theorem antiOne {A : Forms (Fin 2)} (h : KSChern.smooth A)
    (J : KSFull.M ℝ) (i : KSFull.C) (x : KSChern.V) :
    (KSChern.anti h J i 1).val x = A (e i) x + Complex.I • A (Je J i) x := by
  change dd (e i) (fun _ => (1:R2)) x + A (e i) x * 1 + Complex.I •
    (dd (Je J i) (fun _ => (1:R2)) x + A (Je J i) x * 1) = _
  simp [dd]

variable {T : Period → Pair → R2} {g : Pair → R2} {L : LatticeMap} {p q : ℤ}
    (M : Map) (m : Change T g L p q)

def frame (M : Map) (m : Change T g L p q) : (Sec (Fin 2))ˣ where
  val := ⟨fun x => g (M.π x),(unpack m.smoothGauge).comp M.π.contDiff⟩
  inv := ⟨fun x => (g (M.π x))⁻¹,(unpack (m.smoothGauge.inv m.nondegenerate)).comp M.π.contDiff⟩
  val_inv := by
    apply Subtype.ext
    funext x
    have h := m.nondegenerate (M.π x)
    rw [Matrix.isUnit_iff_isUnit_det] at h
    exact Matrix.mul_nonsing_inv _ h
  inv_val := by
    apply Subtype.ext
    funext x
    have h := m.nondegenerate (M.π x)
    rw [Matrix.isUnit_iff_isUnit_det] at h
    exact Matrix.nonsing_inv_mul _ h

def respects (M : Map) (J : KSFull.M ℝ) :=
  ∀ i, M.π (Je J i) = Complex.I • M.π (e i)

theorem intertwines (J : KSFull.M ℝ) (s : respects M J) :
    compatible (moved M m (trueModel m)).smoothness flatSmooth J (frame M m).val := by
  intro i
  apply Subtype.ext
  funext x
  change (KSChern.anti flatSmooth J i (frame M m).val).val x =
    g (M.π x) * (KSChern.anti (moved M m (trueModel m)).smoothness J i 1).val x
  rw [antiZero,antiOne]
  change dd _ (fun y => g (M.π y)) x + Complex.I • dd _ (fun y => g (M.π y)) x =
    g (M.π x)*(chern g (M.π (e i)) _ + Complex.I • chern g (M.π (Je J i)) _)
  rw [directional M m.smoothGauge,directional M m.smoothGauge,s]
  exact (compatibleFrame g m.nondegenerate _ _).symm

theorem square (J : KSFull.M ℝ) (s : respects M J) :
    let op := bar (moved M m (trueModel m)).smoothness J
    op * op = 0 := by
  let U := frameChange (frame M m)
  let D := bar (moved M m (trueModel m)).smoothness J
  have h : bar flatSmooth J = (U:Ops (Fin 2))*D*((U⁻¹ : (Ops (Fin 2))ˣ) : Ops (Fin 2)) :=
    barConjugate (intertwines M m J s)
  have e := flatSquare J
  rw [h] at e
  have u := congrArg (fun X : Ops (Fin 2) => ((U⁻¹ : (Ops (Fin 2))ˣ) : Ops (Fin 2))*X*
      U.val) e
  simpa only [mul_assoc,Units.inv_mul,Units.inv_mul_cancel_left,one_mul,mul_one,
    zero_mul,mul_zero] using u

theorem typeOne (J : KSFull.M ℝ) (s : respects M J) (t : KSTorus.T KSFull.C)
    (i : Colour (Fin 2)) :
    KSFull.antiPart J (KSChern.normalized (trueConn M m) t i) = 0 := by
  have e := normalizedSymbol (moved M m (trueModel m)) J t i
  have h := square M m J s
  rw [h,map_zero] at e
  exact e.symm

end
end KSPull