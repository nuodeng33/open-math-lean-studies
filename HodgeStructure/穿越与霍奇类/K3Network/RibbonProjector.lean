import RibbonGlue

namespace KSRibbon
variable {R K : Type} [Ring R] [CommRing K] [Algebra K R] {P : R} {u t : K}

theorem phase_sub (P : R) (x y z w : K) :
    phase P x y - phase P z w = phase P (x-z) (y-w) := by
  simp only [phase,sub_smul]
  abel

theorem phase_smul (P : R) (a x y : K) :
    a • phase P x y=phase P (a*x) (a*y) := by
  rw [phase,phase,smul_add,smul_smul,smul_smul]

theorem phase_pow (h : P*P=P) (x y : K) :
    (phase P x y)^2=phase P (x^2) (y^2) := by
  rw [pow_two,phase_mul h,pow_two,pow_two]

theorem d₀_act (h : P*P=P) (u t x y : K) :
    d₀ u t (phase P x y)=phase P (d₀ u t x) (d₀ u t y) := by
  simp only [d₀,phase_pow h,phase_smul,smul_eq_mul]

theorem d₁_act (h : P*P=P) (u t x y z w : K) :
    d₁ u t (phase P x y) (phase P z w) =
       phase P (d₁ u t x z) (d₁ u t y w) := by
  simp only [d₁,smul_eq_mul]
  nth_rw 1 [← phase_one (K:=K) P]
  rw [phase_smul,phase_sub,phase_smul,phase_add,phase_mul h,phase_smul]

theorem d₂_act (P : R) (u t x y z w : K) :
    d₂ u t (phase P x y) (phase P z w) =
       phase P (d₂ u t x z) (d₂ u t y w) := by
  simp only [d₂,smul_eq_mul]
  rw [phase_smul P (t-1),phase_add,phase_smul]

def source (z : K) := lam z • (1:R)
def target (z : K) (P : R) := (z*lam z) • (1:R)+((1-z)-z) • (lam z • P)

theorem read_source (P : R) (z : K) :
    source z = phase P (lam z) (lam (1-z)) := by
  rw [source,lam_flip,phase_act,sub_self,zero_smul,add_zero]

theorem read_target (P : R) (z : K) :
    target z P = phase P (z*lam z) ((1-z)*lam (1-z)) := by
  rw [target,lam_flip,phase_act,smul_smul,sub_mul]

theorem coincide {v w : K} (h : P*P=P) (ht : u*t=1) (z : K) (hvw : v*w=1) :
    let X : R := source z
    let Y := target z P
    Split 1 (1-d₀ u t X) (d₁ u t X Y) (d₂ u t X Y) (d₀ u t X)
       (leftA P t z v) (rightA P t z v) (leftC P u t z w) (rightC P u t z w) := by
  dsimp only
  rw [read_source P, read_target, d₀_act h,d₁_act h,d₂_act]
  have hx (x y : K) : 1-phase P x y=phase P (1-x) (1-y) := by
    rw [← phase_one (K:=K) P,phase_sub]
  rw [hx]
  exact opened h ht z hvw

end KSRibbon