import RibbonSplit
namespace KSRibbon

variable {R K : Type} [Ring R] [CommRing K] [Algebra K R] {a b c : R} {u t : K}

def point (a b c : R) := a+b+c
def vary (u t : K) (a b c : R) := u • a+b+t • c
def arm (t : K) (a c : R) := a*c+t • (c*a)

theorem point_valid (h : Table a b c) : point a b c * point a b c = point a b c := by
  calc
    _ = a*a+(a*b+b*a)+(a*c+b*b+c*a)+(b*c+c*b)+c*c := by unfold point; noncomm_ring
    _ = _ := by rw [h.left,h.first,h.middle,h.last,h.right,zero_add,add_zero]; rfl

theorem adjust (h : Table a b c) (hu : u*t=1) : Table (u • a) b (t • c) := by
  have ht : t*u=1 := by rw [mul_comm,hu]
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [smul_mul_assoc,mul_smul_comm,h.left,smul_zero,smul_zero]
  · rw [smul_mul_assoc,mul_smul_comm,← smul_add,h.first]
  · simp only [smul_mul_assoc,mul_smul_comm,smul_smul,hu,ht,one_smul]
    exact h.middle
  · rw [smul_mul_assoc,mul_smul_comm,← smul_add,h.last]
  · rw [smul_mul_assoc,mul_smul_comm,h.right,smul_zero,smul_zero]

theorem rotate (h : Table a b c) (hu : u*t=1) :
    vary u t a b c * arm t a c = arm t a c * point a b c := by
  have A : a*(a*c)=0 := by rw [← mul_assoc,h.left,zero_mul]
  have C : c*(c*a)=0 := by rw [← mul_assoc,h.right,zero_mul]
  have B : (a*c)*c=0 := by rw [mul_assoc,h.right,mul_zero]
  have D : (c*a)*a=0 := by rw [mul_assoc,h.left,mul_zero]
  simp only [vary,arm,point,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,
    smul_add,smul_smul,mul_comm t u,hu,one_smul,b_ab h,b_ab (reverse h),A,B,C,D,
    ← mul_assoc a c a,← mul_assoc c a c,smul_zero]
  abel

theorem restore (h : Table a b c) (hu : u*t=1) :
    point a b c * arm u a c = arm u a c * vary u t a b c := by
  have ht : t*u=1 := by rw [mul_comm,hu]
  have E := rotate (adjust h hu) ht
  simpa only [point,vary,arm,smul_mul_assoc,mul_smul_comm,smul_smul,ht,hu,one_smul] using E

theorem arm_mul (h : Table a b c) (hu : u*t=1) :
    arm u a c * arm t a c = x a c ^ 2 := by
  simp only [arm,x,pow_two,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add,smul_smul,
    mul_comm t u,hu,one_smul,orth h,orth (reverse h),smul_zero]

theorem square_sum (h : Table a b c) (i j : K) :
    (i • a + j • c)^2=(i*j) • x a c := by
  simp only [x,pow_two,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_smul,
    h.left,h.right,smul_zero,zero_add,add_zero,smul_add,mul_comm j i]
  abel

theorem drift (h : Table a b c) (u t : K) :
    defect (point a b c) (vary u t a b c) = ((1-u)*(1-t)) • x a c := by
  have C : point a b c - vary u t a b c = (1-u) • a + (1-t) • c := by
    simp only [point,vary,sub_smul,one_smul]
    abel
  rw [defect,C,square_sum h]

theorem geometry (h : Table a b c) (hu : u*t=1) {i j : K}
    (hs : i*j=((1-u)*(1-t))^2) :
    Reflex (point a b c) (vary u t a b c) (i • arm t a c) (j • arm u a c) := by
  have ht : t*u=1 := by rw [mul_comm,hu]
  refine ⟨point_valid h,point_valid (adjust h hu),?_,?_,?_,?_⟩
  · rw [mul_smul_comm,rotate h hu,smul_mul_assoc]
  · rw [mul_smul_comm,restore h hu,smul_mul_assoc]
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,arm_mul h ht,drift h,
        hs,pow_two ((1-u)*(1-t)),pow_two,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul]
  · rw [smul_mul_assoc,mul_smul_comm,smul_smul,arm_mul h hu,drift h,
        mul_comm j i,hs,pow_two ((1-u)*(1-t)),pow_two,pow_two,smul_mul_assoc,mul_smul_comm,smul_smul]

theorem squeeze (h : Table a b c) (t : K) :
    point a b c * arm t a c * point a b c =
    (y a b c + t • (x a c-y a b c)) * point a b c := by
  have hr : y c b a=x a c-y a b c := by unfold x y; noncomm_ring
  have A : point a b c*(c*a)*point a b c=(x a c-y a b c)*point a b c := by
    rw [← hr,show point a b c=c+b+a by unfold point; abel,corner (reverse h)]
  have B : point a b c*(a*c)*point a b c=y a b c*point a b c := corner h
  rw [arm,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,B,A,add_mul,smul_mul_assoc]

end KSRibbon