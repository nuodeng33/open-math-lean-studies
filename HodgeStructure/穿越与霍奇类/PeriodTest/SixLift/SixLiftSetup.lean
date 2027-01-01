import SixLiftMove

namespace SixLift
variable {R ι : Type*} [CommRing R]

def row (a₁ a₃ a₄ a₆ l k m : R) : R :=
  a₁+l*a₄+m*a₃+m*k*a₆

def change (h w v : R) : R := w*(1-h*w*v)

theorem motion_auto (a₁ a₂ a₃ a₄ a₅ a₆ l k m v : R)
    (I : Finset ι) (B C : ι → R) :
    let w := a₁+a₃+a₅
    let h := a₂-a₅
    let x := change h w v
    let z := row a₁ a₃ a₄ a₆ l k m
    motion a₁ a₂ a₃ a₄ a₅ a₆ l k x (m*x) z (z*w^2*v) I B C (fun _ => 0) = 0 := by
  dsimp only [motion, change, row]
  simp only [mul_zero,Finset.sum_const_zero]
  ring

theorem product_auto {p v m h w : R} (hp : p*v = m*(1-h*w*v)^2) (z : R) :
    p*(z*w^2*v) = z*change h w v*(m*change h w v) := by
  unfold change
  linear_combination z*w^2*hp

def factor (p v h w l k m z : R) : R :=
  p - z*(1+w^2*v)*(z+((l-1)+(k-1)*m)*change h w v)

theorem factor_eq (p v h w l k m z : R) :
    factor p v h w l k m z =
      p - (z+z*w^2*v)*level l k (change h w v) (m*change h w v) z := by
  unfold factor level
  ring

theorem auto_passage {a₁ a₂ a₃ a₄ a₅ a₆ s b g l k m v x z u p φ : R}
    {I : Finset ι} {B C : ι → R}
    (ha : original a₁ a₂ a₃ a₄ a₅ a₆ I B C = 0)
    (hx : x = change (a₂-a₅) (a₁+a₃+a₅) v)
    (hz : z = row a₁ a₃ a₄ a₆ l k m)
    (hu : u = z*(a₁+a₃+a₅)^2*v)
    (hp : p*v = m*(1-(a₂-a₅)*(a₁+a₃+a₅)*v)^2)
    (he : b = factor p v (a₂-a₅) (a₁+a₃+a₅) l k m z)
    (hb : IsUnit b) (hl : l*k = 1)
    (hg : b*g = level l k x (m*x) z)
    (hφ : φ*b = s^2*p) {r t q : R}
    (hv : (pencil s b g l k x (m*x) z u t).hit r = 0) (hq : t*q = 1) :
    (∀ d : R, (t+d)*q = 1+d*q) ∧
    moved a₁ a₂ a₃ a₄ a₅ a₆ l k x (m*x) z u t q I B C (fun _ => 0) = 0 ∧
    φ * ratio l k x (m*x) z u t q I (fun _ => 0) =
      ((pencil s b g l k x (m*x) z u t).value r * q^3 * ∏ _j ∈ I,t*q)^2 := by
  rw [factor_eq] at he
  have hm : motion a₁ a₂ a₃ a₄ a₅ a₆ l k x (m*x) z u I B C (fun _ => 0) = 0 := by
    rw [hu, hx, hz]
    exact motion_auto _ _ _ _ _ _ _ _ _ _ _ _ _
  rw [← hu, ← hx] at he
  have hp' : p*u = z*x*(m*x) := by
    rw [hu,hx]
    exact product_auto hp z
  simpa only [add_zero] using passage ha hm hb hl hp' he hg hφ hv hq

end SixLift
