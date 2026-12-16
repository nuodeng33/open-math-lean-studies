import MAISO4Balance

/-! # Coefficients of the pair-row germ, including exact stationarity -/
open scoped BigOperators Classical Topology
open Filter Set MeasureTheory
namespace MAIS.O4.Endpoint
noncomputable section
open O4FirstCap Rank SparseUniform

def va (a g b : ℝ) := 2*(a-1)/3+b+g/2-(a+2)*(b+g)^4/(12*a^3*g)
def vg (a g b : ℝ) := (a-1)/2+b+2*g/3+J a*((b+g)^3/g-(b+g)^4/(4*g^2))
def vb (a g b : ℝ) := a+2*b+g-1+J a*(b+g)^3/g

def da (q a g b : ℝ) := q*(1-q)*(2*(a-1)/3+b)+q^2*va a g b
def dg (q a g b : ℝ) := q*(1-q)*b^3/(3*g^2)+q^2*vg a g b
def db (q a g b : ℝ) := 2*b*(1-q)^2+q*(1-q)*(a-1+2*b-b^2/g)+q^2*vb a g b

def bb (q a g b : ℝ) := (1-q)^2+q*(1-q)*(1-b/g)+q^2*(1+3*J a*(b+g)^2/(2*g))
def cc (q a g b : ℝ) := -q*(1-q)/(3*g)+q^2*J a*(b+g)/g
def dd (q a g : ℝ) := q^2*J a/(4*g)

theorem shift (q a g b r : ℝ) :
    core q a g (b+r) = core q a g b + db q a g b*r + bb q a g b*r^2 +
      cc q a g b*r^3 + dd q a g*r^4 := by
  unfold core u0 v0 base db vb bb cc dd
  ring

theorem bias_id (q a x : ℝ) (ha : 0 < a) :
    db q a (-a) (a*x) = a*dh q x-2*dc q x := by
  unfold db vb J dh dc
  field_simp
  ring

theorem scale_id (q a x : ℝ) (ha : 0 < a) :
    da q a (-a) (a*x)-dg q a (-a) (a*x)+x*db q a (-a) (a*x) =
    2*(a*hx q x-cx q x) := by
  unfold da dg db va vg vb J hx cx
  field_simp
  ring

def slope (q : ℝ) := dg q (A q) (-A q) (B q)
def ref (q : ℝ) := core q (A q) (-A q) (B q)

theorem stationary : ∀ᶠ q in small, da q (A q) (-A q) (B q) = slope q ∧
    db q (A q) (-A q) (B q) = 0 := by
  filter_upwards [branch] with q h
  obtain ⟨_,_,ha,_,_,hc,hd⟩ := h
  have h₁ := bias_id q _ (root q) ha
  have h₂ := scale_id q _ (root q) ha
  rw [hd,sub_self] at h₁
  rw [h₁,hc,sub_self,mul_zero,mul_zero,add_zero] at h₂
  exact ⟨sub_eq_zero.mp h₂,h₁⟩

#print axioms stationary
#print axioms shift

end
end MAIS.O4.Endpoint
