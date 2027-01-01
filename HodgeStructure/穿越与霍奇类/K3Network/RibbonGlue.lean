import RibbonScalars
namespace KSRibbon
variable {R K : Type} [Ring R] [CommRing K] [Algebra K R] {P : R} {u t : K}

def phase (P : R) (x y : K) := x • (1-P)+y • P

theorem phase_mul (h : P*P=P) (x y z w : K) :
    phase P x y * phase P z w = phase P (x*z) (y*w) := by
  have c : (1-P)*(1-P)=1-P := by noncomm_ring [h]
  have d : (1-P)*P=0 := by noncomm_ring [h]
  have e : P*(1-P)=0 := by noncomm_ring [h]
  simp only [phase,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
    c,d,e,h,smul_zero,add_zero,zero_add,mul_comm z x,mul_comm w y]

theorem phase_add (P : R) (x y z w : K) :
    phase P x y + phase P z w = phase P (x+z) (y+w) := by
  simp only [phase,add_smul]
  abel

theorem phase_one (P : R) : phase P (1:K) 1 = 1 := by
  simp [phase]

theorem phase_act (P : R) (x y : K) :
    phase P x y=x • (1:R)+(y-x) • P := by
  rw [phase,smul_sub,sub_smul]
  abel

theorem sat (r₀ x y r : K) (h : y-x=r₀*r) :
    phase P x y=x • (1:R)+r • (r₀ • P) := by
  rw [phase_act,h,smul_smul,mul_comm r₀]

def leftA (P : R) (t z v : K) := phase P (low t z) (v*low t (1-z))
def rightA (P : R) (t z v : K) := phase P (high t z) (v*high t (1-z))
def leftC (P : R) (u t z v : K) := phase P (dual u t z) (v*dual u t (1-z))
def rightC (P : R) (u t z v : K) := phase P (tip u t z) (v*tip u t (1-z))

theorem framing (h : P*P=P) (ht : u*t=1) (z v w : K) :
    leftA P t z v * leftC P u t z w+rightA P t z v*rightC P u t z w =
      phase P (1:K) (v*w) := by
  unfold leftA leftC rightA rightC
  rw [phase_mul h,phase_mul h,phase_add,frame_sum ht]
  congr 1
  calc
    _ = v*w*(low t (1-z)*dual u t (1-z)+high t (1-z)*tip u t (1-z)) := by ring
    _ = _ := by rw [frame_sum ht,mul_one]

theorem transition (h : P*P=P) (ht : u*t=1) (z : K) :
    leftA P t z t * leftC P u t z t+rightA P t z t*rightC P u t z t =
      (1-P)+(t^2) • P := by
  rw [framing h ht,phase,one_smul,pow_two]

theorem opposite (h : P*P=P) (ht : u*t=1) (z : K) :
    leftA P t z u * leftC P u t z u+rightA P t z u*rightC P u t z u =
      (1-P)+(u^2) • P := by
  rw [framing h ht,phase,one_smul,pow_two]

def dTop (P : R) (u t z : K) :=
  phase P (1-d₀ u t (lam z)) (1-d₀ u t (lam (1-z)))
def dHi (P : R) (u t z : K) :=
  phase P (d₁ u t (lam z) (z*lam z)) (d₁ u t (lam (1-z)) ((1-z)*lam (1-z)))
def dLo (P : R) (u t z : K) :=
  phase P (d₂ u t (lam z) (z*lam z)) (d₂ u t (lam (1-z)) ((1-z)*lam (1-z)))
def dBot (P : R) (u t z : K) :=
  phase P (d₀ u t (lam z)) (d₀ u t (lam (1-z)))

theorem phases {v w : K} (hvw : v*w=1) (a b : K) : w*a*(v*b)=a*b := by
  calc
    _ = (v*w)*(a*b) := by ring
    _ = _ := by rw [hvw,one_mul]

theorem opened {v w : K} (h : P*P=P) (ht : u*t=1) (z : K) (hvw : v*w=1) :
    Split 1 (dTop P u t z) (dHi P u t z) (dLo P u t z) (dBot P u t z)
        (leftA P t z v) (rightA P t z v) (leftC P u t z w) (rightC P u t z w) := by
  constructor
  · rw [framing h ht,hvw,phase_one]
  · rw [leftC,leftA,dTop,phase_mul h,phases hvw,diagonal_top ht,diagonal_top ht]
  · rw [leftC,rightA,dHi,phase_mul h,phases hvw,off_right,off_right]
  · rw [rightC,leftA,dLo,phase_mul h,phases hvw,off_left,off_left]
  · rw [rightC,rightA,dBot,phase_mul h,phases hvw,diagonal_bottom,diagonal_bottom]
  all_goals simp

end KSRibbon