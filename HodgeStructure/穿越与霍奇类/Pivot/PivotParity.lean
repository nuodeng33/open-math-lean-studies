import PivotSurface

namespace Pivot
variable {R k : Type*} [CommRing R] [CommRing k] {π : R →+* k}
variable {ι : ℤ →+* R} {K j e : ℤ}

theorem even_lost (h : π (ι 2)=0) {u : ℤ} (hu : 2 ∣ u) :
    π (ι u)=0 := by
  obtain ⟨d,rfl⟩ := hu
  rw [map_mul,map_mul,h,zero_mul]

theorem odd_unit (h : π (ι 2)=0) {u : ℤ} (hu : ∃ j : ℤ, u=1+2*j) :
    IsUnit (π (ι u)) := by
  obtain ⟨d,rfl⟩ := hu
  rw [map_add,map_one,map_mul,map_add,map_one,map_mul,h,zero_mul,add_zero]
  exact isUnit_one

def step (ι : ℤ →+* R) (K j e : ℤ) (u n x : R) : R :=
  ι K*u+(1+ι e*ι K)*n-ι j*x

theorem step_read (h : π (ι 2)=0) (hu : 2 ∣ K) (hv : 2 ∣ j)
    (u n x : R) : π (step ι K j e u n x) = π n := by
  simp only [step,map_sub,map_mul,map_add,map_one,even_lost h hu,even_lost h hv]
  ring

def options (K ε b j : ℤ) : Prop :=
    (K=2 ∧ ε=0 ∧ b=2 ∧ j=2) ∨
    (K=4 ∧ ε=1 ∧ b=1 ∧ j=24) ∨
    (K=4 ∧ ε=0 ∧ b=2 ∧ j=4)

def axes (P : Supply R) (ι : ℤ →+* R) (K j e : ℤ) : Prop :=
  ∃ (d l : ℤ) (u v w z x y : R),
     2 ∣ d ∧ 2 ∣ l ∧
     plane P (step ι K j e u 1 x) (step ι K j e v (ι d) y) ∧
     plane P (step ι K j e w (ι l) x) (step ι K j e z 1 y)

end Pivot
