import KummerBranches

namespace CurveLift

/-- 1, Delta, delta, point after a functional on the abelian variables. -/
@[ext] structure Row where
  rk : ℚ
  exc : ℚ
  ort : ℚ
  pt : ℚ

def twist (v a b : ℚ) (r : Row) : Row :=
  ⟨r.rk,r.exc+a*r.rk,r.ort+b*r.rk,
    r.pt-4*a*r.exc+v*b*r.ort+(-4*a^2+v*b^2)*r.rk/2⟩

theorem combineTwists (v a b c d : ℚ) (r : Row) :
    twist v c d (twist v a b r) = twist v (a+c) (b+d) r := by
  ext <;> simp only [twist] <;> ring

structure Before where
  rk : ℚ
  line : ℚ
  pt : ℚ

def hidden (B W : ℚ) : Before := ⟨B+4*W,2*W,-10*W⟩

def quotientRow (r : Before) : Row := ⟨2*r.rk,-r.rk,r.line,r.pt-2*r.rk⟩

def withGraphs (r : Row) (p m : ℚ) : Row :=
  ⟨r.rk-2*m-2*p,r.exc+2*p,r.ort,r.pt+4*p⟩

def raw (W p m : ℚ) := withGraphs (quotientRow (hidden (W+p+m) W)) p m

theorem firstTwist (v W p m : ℚ) :
    twist v (1/2) 0 (raw W p m) = ⟨10*W,p-m,2*W,-15*W⟩ := by
  ext <;> simp only [twist,raw,withGraphs,quotientRow,hidden] <;> ring

theorem centered (v W p m : ℚ) :
    twist v (1/2) (-1/5) (raw W p m) =
      ⟨10*W,p-m,0,10*W*(-3/2-v/50)⟩ := by
  have eq : twist v (1/2) (-1/5) (raw W p m) =
      twist v 0 (-1/5) (twist v (1/2) 0 (raw W p m)) := by rw [combineTwists]; norm_num
  rw [eq,firstTwist]
  ext <;> simp only [twist] <;> ring

def thetaRow := hidden 80 128
def coreRow := quotientRow thetaRow
def fullRow := raw 128 (-24) (-24)

theorem rankIdentity : fullRow = withGraphs coreRow (-24) (-24) := by
  unfold fullRow raw coreRow thetaRow
  norm_num

theorem firstWeights :
    9*thetaRow.rk = 5328 ∧ thetaRow.line/thetaRow.rk = 16/37 ∧
    9*coreRow.rk = 10656 ∧ coreRow.exc/coreRow.rk = -1/2 ∧
    coreRow.ort/coreRow.rk = 8/37 := by
  norm_num [thetaRow,hidden,coreRow,quotientRow]

theorem finalWeights :
    9*fullRow.rk = 11520 ∧ 18*24/(9*fullRow.rk) = 3/80 ∧
    coreRow.rk/fullRow.rk = 37/40 ∧ fullRow.exc/fullRow.rk = -1/2 ∧
    fullRow.ort/fullRow.rk = 1/5 := by
  rw [rankIdentity]
  norm_num [withGraphs,thetaRow,hidden,coreRow,quotientRow]

theorem pointReadout (v : ℚ) (h : v = -8 ∨ v = -16) :
    let a := (twist v (1/2) (-1/5) fullRow).pt / fullRow.rk
    a = -67/50 ∨ a = -59/50 := by
  have val := finalWeights.1
  dsimp only
  unfold fullRow at *
  rw [centered]
  have hr : (raw 128 (-24) (-24)).rk = 1280 := by linarith
  rcases h with e|e <;> norm_num [hr,e]

theorem eighthReadout (v : ℚ) :
    let a := twist v (1/2) (-1/5) (raw 0 24 (-24))
    a.rk = 0 ∧ a.ort = 0 ∧ a.pt = 0 ∧ a.exc = 48 ∧
      2*a.exc/fullRow.rk = 3/40 := by
  have hr : fullRow.rk = 1280 := by linarith only [finalWeights.1]
  dsimp only
  rw [centered]
  norm_num [hr]

end CurveLift
