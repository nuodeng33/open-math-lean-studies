import PivotGateFactor

namespace PivotGate

open LinearMap

variable {R : Type*} [Ring R] {e q a b : R}
variable {T : Type*} [Ring T] (ρ : R →+* T)

theorem kill_middle (h : ρ e = 0) (x y : R) : ρ (y*e*x) = 0 := by
  rw [map_mul,map_mul,h,mul_zero,zero_mul]

def Pass (ρ : R →+* T) (q z : R) : Prop :=
  ∃ x y p : R, x*q=x ∧ q*y=y ∧ p*p=p ∧ p*q=p ∧ q*p=p ∧ ρ p=0 ∧ z=x*p*y

theorem pass (he : e*e=e) (hq : q*q=q) (hr : ρ e=0) {n : ℕ} (h : (error e b q a)^n = 0) :
    Pass ρ q e := by
  obtain ⟨x,y,hf,hx,hy,hex,_⟩ := ends he hq h
  obtain ⟨hp,hpr,hpl,hc⟩ := middle hx hy hf hex
  exact ⟨x,y,y*e*x,hx,hy,hp,hpr,hpl,kill_middle ρ hr x y,hc.symm⟩

end PivotGate
