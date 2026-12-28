module

public import ARealIndex.SpherePotential

@[expose] public section

namespace MultiplicationBudget.ARealIndex.Sphere
open AQuadric
noncomputable section

variable (d : Input ℝ)

def near (z : ℝ) : Prop := |eta d*z^2| < 1

theorem near_pos (z : ℝ) (h : near d z) :
    0 < (1-eta d*z^2)/2 ∧ 0 < (1+eta d*z^2)/2 := by
  have hh := abs_lt.mp h
  exact ⟨by linarith [hh.2],by linarith [hh.1]⟩

theorem normalized_conic (ht : d.T ≠ 0) (σ c s z : ℝ) (hσ : σ^2=1)
    (hcs : c^2+s^2=1) (hz : near d z) :
    d.projective (normU d σ c z) (normW d σ c z) (normL d s z) z = 0 := by
  obtain ⟨ha,hb⟩ := near_pos d z hz
  have hα : (alpha d z)^2=(1-eta d*z^2)/2 := Real.sq_sqrt ha.le
  have hβ : (beta0 d z)^2=(1+eta d*z^2)/2 := Real.sq_sqrt hb.le
  have hT : Real.sqrt |d.T| ≠ 0 := Real.sqrt_ne_zero'.2 (abs_pos.mpr ht)
  have hS : (Real.sqrt |d.T|)^2=|d.T| := Real.sq_sqrt (abs_nonneg _)
  have hnorm : (σ*alpha d z)^2-(beta0 d z*c)^2-(beta0 d z*s)^2= -(eta d*z^2) := by
    rw [mul_pow,mul_pow,mul_pow,hσ,one_mul,hα,hβ]
    linear_combination -((1+eta d*z^2)/2)*hcs
  have h2u : 2*normU d σ c z*normW d σ c z =
      (if 0 < d.T then (σ*alpha d z)^2-(beta0 d z*c)^2
       else -((σ*alpha d z)^2-(beta0 d z*c)^2)) := by
    unfold normU normW invU invW
    split <;> field_simp [sqrt_two_ne] <;> rw [sqrt_two_sq] <;> ring
  unfold Input.projective
  rw [h2u]
  unfold normL beta center
  have he : eta d = d.disc/(4*|d.T|) := rfl
  by_cases H : 0 < d.T
  · rw [ite_eq_left H, show (σ*alpha d z)^2-(beta0 d z*c)^2 =
      (beta0 d z*s)^2-eta d*z^2 by linarith]
    rw [he,abs_of_pos H]
    rw [abs_of_pos H] at hT hS
    field_simp [hT,ht]
    rw [hS]
    unfold Input.disc
    linear_combination (4*d.middle^2*z^2)*hS
  · have H' : d.T < 0 := lt_of_le_of_ne (le_of_not_gt H) ht
    rw [ite_eq_right H, show (σ*alpha d z)^2-(beta0 d z*c)^2 =
      (beta0 d z*s)^2-eta d*z^2 by linarith]
    rw [he,abs_of_neg H']
    rw [abs_of_neg H'] at hT hS
    field_simp [hT,ht]
    rw [hS]
    unfold Input.disc
    linear_combination (4*d.middle^2*z^2)*hS

def localCos (ε s : ℝ) : ℝ := ε*Real.sqrt (1-s^2)

theorem localCos_circle (ε s : ℝ) (hε : ε^2=1) (hs : |s| < 1) :
    (localCos ε s)^2+s^2=1 := by
  have hsq : 0 ≤ 1-s^2 := by
    have hh := abs_lt.mp hs
    nlinarith [mul_nonneg (sub_nonneg.mpr hh.2.le) (show 0 ≤ 1+s by linarith [hh.1])]
  unfold localCos
  rw [mul_pow,hε,Real.sq_sqrt hsq,one_mul]
  ring

def localU (σ ε s z : ℝ) : ℝ := normU d σ (localCos ε s) z
def localW (σ ε s z : ℝ) : ℝ := normW d σ (localCos ε s) z

def localF (σ ε s z : ℝ) : ℝ :=
  d.homogeneous (localU d σ ε s z) (localW d σ ε s z) (normL d s z) z

theorem local_conic (ht : d.T ≠ 0) (σ ε s z : ℝ) (hσ : σ^2=1) (hε : ε^2=1)
    (hs : |s| < 1) (hz : near d z) :
    d.projective (localU d σ ε s z) (localW d σ ε s z) (normL d s z) z=0 :=
  normalized_conic d ht _ _ _ _ hσ (localCos_circle ε s hε hs) hz

def Q (t y : ℝ) : ℝ := beta d (t^3)*y+center d*t^2

theorem normL_scale (t y : ℝ) : normL d (t*y) (t^3)=t*Q d t y := by
  unfold normL Q
  ring

def U (σ ε t y : ℝ) : ℝ := localU d σ ε (t*y) (t^3)
def W (σ ε t y : ℝ) : ℝ := localW d σ ε (t*y) (t^3)

def Wtilde (σ ε t y : ℝ) : ℝ :=
  (d.T*(Q d t y)^2-d.middle*Q d t y*t^2+d.offset*t^4)/(2*U d σ ε t y)

def Utilde (σ ε t y : ℝ) : ℝ :=
  (d.T*(Q d t y)^2-d.middle*Q d t y*t^2+d.offset*t^4)/(2*W d σ ε t y)

theorem W_scale (ht : d.T ≠ 0) (σ ε t y : ℝ) (hσ : σ^2=1) (hε : ε^2=1)
    (hs : |t*y| < 1) (hz : near d (t^3)) (hu : U d σ ε t y ≠ 0) :
    W d σ ε t y = t^2*Wtilde d σ ε t y := by
  have h := local_conic d ht σ ε (t*y) (t^3) hσ hε hs hz
  unfold Input.projective at h
  rw [normL_scale] at h
  change 2*U d σ ε t y*W d σ ε t y-d.T*(t*Q d t y)^2+
    d.middle*(t*Q d t y)*t^3-d.offset*(t^3)^2=0 at h
  unfold Wtilde
  field_simp
  linear_combination h

theorem U_scale (ht : d.T ≠ 0) (σ ε t y : ℝ) (hσ : σ^2=1) (hε : ε^2=1)
    (hs : |t*y| < 1) (hz : near d (t^3)) (hw : W d σ ε t y ≠ 0) :
    U d σ ε t y = t^2*Utilde d σ ε t y := by
  have h := local_conic d ht σ ε (t*y) (t^3) hσ hε hs hz
  unfold Input.projective at h
  rw [normL_scale] at h
  change 2*U d σ ε t y*W d σ ε t y-d.T*(t*Q d t y)^2+
    d.middle*(t*Q d t y)*t^3-d.offset*(t^3)^2=0 at h
  unfold Utilde
  field_simp
  linear_combination h

def scaledSphereU (σ ε t y : ℝ) : ℝ :=
  let u := U d σ ε t y
  let v := Wtilde d σ ε t y
  let q := Q d t y
  q^3*(d.p*t^2*v+d.q*u) - d.p*d.q*t*q^4/2 - 2*t*q^2*u*v +
    d.cubic u (t^2*v) (t*q)+t^3*d.quadratic u (t^2*v) (t*q)+t^6*d.linear u (t^2*v) (t*q)

def scaledSphereW (σ ε t y : ℝ) : ℝ :=
  let w := W d σ ε t y
  let v := Utilde d σ ε t y
  let q := Q d t y
  q^3*(d.p*w+d.q*t^2*v) - d.p*d.q*t*q^4/2 - 2*t*q^2*v*w +
    d.cubic (t^2*v) w (t*q)+t^3*d.quadratic (t^2*v) w (t*q)+t^6*d.linear (t^2*v) w (t*q)

theorem scaledSphereU_eq (ht : d.T ≠ 0) (σ ε t y : ℝ) (hσ : σ^2=1) (hε : ε^2=1)
    (hs : |t*y| < 1) (hz : near d (t^3)) (hu : U d σ ε t y ≠ 0) :
    localF d σ ε (t*y) (t^3) = t^3*scaledSphereU d σ ε t y := by
  unfold localF
  change d.homogeneous (U d σ ε t y) (W d σ ε t y) (normL d (t*y) (t^3)) (t^3) = _
  rw [W_scale d ht σ ε t y hσ hε hs hz hu,normL_scale]
  unfold scaledSphereU Input.homogeneous Input.quart
  ring

theorem scaledSphereW_eq (ht : d.T ≠ 0) (σ ε t y : ℝ) (hσ : σ^2=1) (hε : ε^2=1)
    (hs : |t*y| < 1) (hz : near d (t^3)) (hw : W d σ ε t y ≠ 0) :
    localF d σ ε (t*y) (t^3) = t^3*scaledSphereW d σ ε t y := by
  unfold localF
  change d.homogeneous (U d σ ε t y) (W d σ ε t y) (normL d (t*y) (t^3)) (t^3) = _
  rw [U_scale d ht σ ε t y hσ hε hs hz hw,normL_scale]
  unfold scaledSphereW Input.homogeneous Input.quart
  ring

theorem scaledSphereU_zero (σ ε y : ℝ) :
    scaledSphereU d σ ε 0 y =
      (d.q*localU d σ ε 0 0*(beta d 0)^3)*y^3+d.axis*(localU d σ ε 0 0)^3/3 := by
  simp [scaledSphereU,Q,U,Input.cubic]
  ring

theorem scaledSphereW_zero (σ ε y : ℝ) :
    scaledSphereW d σ ε 0 y =
      (d.p*localW d σ ε 0 0*(beta d 0)^3)*y^3+d.κ*(localW d σ ε 0 0)^3/3 := by
  simp [scaledSphereW,Q,W,Input.cubic]
  ring

end
end MultiplicationBudget.ARealIndex.Sphere
