module

public import ARealIndexFrame.SphereGradientBridge

@[expose] public section
namespace MultiplicationBudget.ARealIndexLocal
open AQuadric Set
open MultiplicationBudget.ARealIndex.Sphere
noncomputable section

def rad2 (p : ℝ × ℝ) := Real.sqrt (p.1^2+p.2^2)

theorem rad2_sq (p : ℝ × ℝ) : rad2 p^2=p.1^2+p.2^2 :=
  Real.sq_sqrt (by positivity)

theorem rad2_nonneg (p : ℝ × ℝ) : 0≤rad2 p := Real.sqrt_nonneg _

def diskBack (η σ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (σ*Real.sqrt (p.1^2+p.2^2-η),p.1,p.2)

def diskTo (p : ℝ × ℝ × ℝ) : ℝ × ℝ := p.2

def surfaceEq (η : ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  p.1^2-p.2.1^2-p.2.2^2 = -η

def ballEq (R : ℝ) (p : ℝ × ℝ × ℝ) : Prop :=
  p.1^2+p.2.1^2+p.2.2^2≤R^2

theorem diskBack_surface (η σ : ℝ) (hη : η<0) (hσ : σ^2=1) (p : ℝ × ℝ) :
    surfaceEq η (diskBack η σ p) := by
  unfold surfaceEq diskBack
  dsimp only
  rw [mul_pow,hσ,Real.sq_sqrt (by nlinarith [sq_nonneg p.1,sq_nonneg p.2]),one_mul]
  ring

theorem diskTo_diskBack (η σ : ℝ) (p : ℝ × ℝ) : diskTo (diskBack η σ p)=p := rfl

theorem diskBack_diskTo (η σ : ℝ) (p : ℝ × ℝ × ℝ)
    (h : surfaceEq η p) (hσ : σ^2=1) (hs : 0≤σ*p.1) :
    diskBack η σ (diskTo p)=p := by
  have he : p.2.1^2+p.2.2^2-η=p.1^2 := by unfold surfaceEq at h; linarith
  have hs' : |p.1|=σ*p.1 := by
    rw [←Real.sqrt_sq_eq_abs,←show (σ*p.1)^2=p.1^2 by rw [mul_pow,hσ,one_mul],Real.sqrt_sq hs]
  apply Prod.ext
  · change σ*Real.sqrt (p.2.1^2+p.2.2^2-η)=p.1
    rw [he,Real.sqrt_sq_eq_abs,hs']
    rw [←mul_assoc,←pow_two,hσ,one_mul]
  · rfl

theorem diskBack_ball (η σ R : ℝ) (hη : η<0) (hσ : σ^2=1) (p : ℝ × ℝ) :
    ballEq R (diskBack η σ p) ↔ rad2 p^2≤(R^2+η)/2 := by
  have h := diskBack_surface η σ hη hσ p
  unfold surfaceEq diskBack at h
  unfold ballEq diskBack
  dsimp only at h ⊢
  rw [rad2_sq]
  constructor <;> intro H <;> linarith

def ringBack (η m : ℝ) (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let x := rad2 p-m
  let r := Real.sqrt (x^2+η)
  (x,r*p.1/rad2 p,r*p.2/rad2 p)

def ringTo (m : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  ((m+p.1)*p.2.1/rad2 p.2,(m+p.1)*p.2.2/rad2 p.2)

theorem ringBack_rad (η m : ℝ) (hη : 0<η) (p : ℝ × ℝ) (hp : 0<rad2 p) :
    rad2 (ringBack η m p).2=Real.sqrt ((rad2 p-m)^2+η) := by
  have hsq := rad2_sq p
  have hh : 0≤(rad2 p-m)^2+η := by positivity
  have H : (ringBack η m p).2.1^2+(ringBack η m p).2.2^2=(rad2 p-m)^2+η := by
    unfold ringBack; dsimp only
    rw [div_pow,div_pow,mul_pow,mul_pow,Real.sq_sqrt hh]
    field_simp [hp.ne']
    rw [hsq]
  change Real.sqrt ((ringBack η m p).2.1^2+(ringBack η m p).2.2^2)=_
  rw [H]

theorem ringBack_surface (η m : ℝ) (hη : 0<η) (p : ℝ × ℝ) (hp : 0<rad2 p) :
    surfaceEq η (ringBack η m p) := by
  have H := rad2_sq (ringBack η m p).2
  rw [ringBack_rad η m hη p hp,Real.sq_sqrt (by positivity)] at H
  unfold surfaceEq
  change (rad2 p-m)^2-(ringBack η m p).2.1^2-(ringBack η m p).2.2^2= -η
  linarith

theorem ringTo_ringBack (η m : ℝ) (hη : 0<η) (p : ℝ × ℝ) (hp : 0<rad2 p) :
    ringTo m (ringBack η m p)=p := by
  have H := ringBack_rad η m hη p hp
  unfold ringTo
  rw [H]
  unfold ringBack
  dsimp only
  have hr : 0<Real.sqrt ((rad2 p-m)^2+η) := Real.sqrt_pos.mpr (by positivity)
  apply Prod.ext <;> dsimp only
  all_goals field_simp [hp.ne',hr.ne']; ring

theorem surface_rad (η : ℝ) (_hη : 0<η) (p : ℝ × ℝ × ℝ) (hs : surfaceEq η p) :
    rad2 p.2=Real.sqrt (p.1^2+η) := by
  unfold surfaceEq at hs
  unfold rad2
  rw [show p.2.1^2+p.2.2^2=p.1^2+η by linarith]

theorem ringTo_rad (m : ℝ) (p : ℝ × ℝ × ℝ) (hp : 0<rad2 p.2) (hm : 0<m+p.1) :
    rad2 (ringTo m p)=m+p.1 := by
  have H : (ringTo m p).1^2+(ringTo m p).2^2=(m+p.1)^2 := by
    unfold ringTo; dsimp only
    rw [div_pow,div_pow,mul_pow,mul_pow]
    field_simp [hp.ne']
    rw [rad2_sq]
  unfold rad2
  change Real.sqrt ((ringTo m p).1^2+(ringTo m p).2^2)=_
  rw [H,Real.sqrt_sq hm.le]

theorem ringBack_ringTo (η m : ℝ) (hη : 0<η) (p : ℝ × ℝ × ℝ)
    (hs : surfaceEq η p) (hm : 0<m+p.1) :
    ringBack η m (ringTo m p)=p := by
  have hr := surface_rad η hη p hs
  have hp : 0<rad2 p.2 := by rw [hr]; positivity
  have H := ringTo_rad m p hp hm
  unfold ringBack
  rw [H,show m+p.1-m=p.1 by ring]
  dsimp only
  rw [←hr]
  apply Prod.ext
  · rfl
  apply Prod.ext <;> dsimp only [ringTo]
  all_goals field_simp [hp.ne',hm.ne']

theorem ringBack_ball (η m R : ℝ) (hη : 0<η) (p : ℝ × ℝ) (hp : 0<rad2 p) :
    ballEq R (ringBack η m p) ↔ (rad2 p-m)^2 ≤ (R^2-η)/2 := by
  have H := ringBack_surface η m hη p hp
  unfold surfaceEq at H
  unfold ballEq
  change (rad2 p-m)^2+(ringBack η m p).2.1^2+(ringBack η m p).2.2^2≤R^2 ↔ _
  change (rad2 p-m)^2-(ringBack η m p).2.1^2-(ringBack η m p).2.2^2= -η at H
  constructor <;> intro hh <;> linarith

end
end MultiplicationBudget.ARealIndexLocal
