import RibbonModel
import Mathlib.Tactic.Ring

namespace KSRibbon
variable {R K : Type} [Ring R] [CommRing K] [Algebra K R] {u t : K} {a b c : R}

structure Split (q m n o p row₀ row₁ col₀ col₁ : R) : Prop where
  main : row₀ * col₀ + row₁ * col₁ = q
  ul : col₀ * row₀ = m
  ur : col₀ * row₁ = n
  ll : col₁ * row₀ = o
  lr : col₁ * row₁ = p
  fix₀ : q * row₀ = row₀
  fix₁ : q * row₁ = row₁
  ret₀ : col₀ * q = col₀
  ret₁ : col₁ * q = col₁

theorem abstract_split {p q f g : R} (h : Reflex p q f g) :
    Split q ((1-(defect p q)^2)*p) ((1+defect p q)*(p*f*p)) (p*g*p)
      ((defect p q)^2*p) (q*p) (f*p) ((1+defect p q)*p*q) (g*q) := by
  refine ⟨identity_row h,identity_left h,identity_upper h,identity_lower h,identity_right h,
       ?_,?_,?_,?_⟩
  · rw [← mul_assoc,h.hq]
  · rw [← mul_assoc,h.fwd,mul_assoc,h.hp]
  · rw [mul_assoc _ q q,h.hq]
  · rw [mul_assoc _ q q,h.hq]

def delta (u t : K) := (t-1)^2*u
def rise (u t : K) := (t-1)*u
def fall (u t : K) := (t-1)^3*u

theorem delta_eq (ht : u*t=1) : (1-u)*(1-t)= -delta u t := by
  calc
    _ = -delta u t + (1-u*t)*(1-t) := by unfold delta; ring
    _ = _ := by rw [ht]; ring

theorem scale_eq (ht : u*t=1) : rise u t * fall u t = ((1-u)*(1-t))^2 := by
  rw [delta_eq ht]
  unfold rise fall delta
  ring

theorem center_eq (h : Table a b c) (ht : u*t=1) :
    defect (point a b c) (vary u t a b c) = -(delta u t • x a c) := by
  rw [drift h,delta_eq ht,neg_smul]

theorem upper_eq (F G : R) (ht : u*t=1) :
    rise u t • (G+t • (F-G)) = (t-1) • (F+(u-1) • G) := by
  rw [rise,mul_smul]
  congr 1
  rw [smul_add u G,smul_smul u t,ht,one_smul,sub_smul,one_smul]
  abel

theorem lower_eq (F G : R) (ht : u*t=1) :
    fall u t • (G+u • (F-G)) = ((t-1)^3*u^2) • (F+(t-1) • G) := by
  rw [fall,pow_two u,mul_smul,mul_smul ((t-1)^3),mul_smul u u]
  congr 1
  rw [smul_add u F,sub_smul,one_smul,smul_sub u F G,smul_sub u (t • G),smul_smul u t,ht,one_smul]
  abel

def d₀ (u t : K) (F : R) := (delta u t)^2 • (F^2)
def d₁ (u t : K) (F G : R) := (t-1) • ((1-delta u t • F) * (F+(u-1) • G))
def d₂ (u t : K) (F G : R) := ((t-1)^3*u^2) • (F+(t-1) • G)

theorem positive_square (z : K) (F : R) :
    (-(z • F))^2 = z^2 • (F^2) := by
  rw [neg_sq,pow_two,pow_two z,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem forward (h : Table a b c) (ht : u*t=1) :
    ∃ r s m n : R, Split (vary u t a b c)
       ((1 - d₀ u t (x a c))*point a b c)
       (d₁ u t (x a c) (y a b c)*point a b c)
       (d₂ u t (x a c) (y a b c)*point a b c)
       (d₀ u t (x a c)*point a b c) r s m n := by
  have F := abstract_split (geometry h ht (scale_eq ht))
  have hS (i j : K) : point a b c*(i • arm j a c)*point a b c =
      (i • (y a b c + j • (x a c-y a b c)))*point a b c := by
    rw [mul_smul_comm,smul_mul_assoc,squeeze h,smul_mul_assoc]
  rw [center_eq h ht,positive_square,← sub_eq_add_neg,hS,hS,
      upper_eq _ _ ht,lower_eq _ _ ht,← mul_assoc (1-delta _ _ • _),mul_smul_comm] at F
  exact ⟨_,_,_,_,F⟩

end KSRibbon