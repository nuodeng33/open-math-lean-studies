import StarTriple

namespace StarKernel

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

structure Four (q : Form V) (b a u c d : V) : Prop where
  left : Triple q b a c d
  right : Triple q b u c d
  au : q a u = 0

variable {q : Form V} {b a u c d : V}

def axis (b a u c d : V) : V := b+b+a+c+d+u

theorem axis_pair (h : Four q b a u c d) :
    q (axis b a u c d) (axis b a u c d) = 0 ∧
    q (axis b a u c d) (a-u) = 0 ∧ q (a-u) (a-u) = -4 := by
  have p := h.left
  have t := h.right
  simp only [axis, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
    p.symm a b, p.symm c b,p.symm d b,p.symm u b,p.symm c a,p.symm d a,
    p.symm d c,p.symm u a,p.symm c u,p.symm d u,p.bb,p.aa,p.cc,p.dd,
    t.aa,p.ba,p.bc,p.bd,t.ba,p.ac,p.ad,p.cd,t.ac,t.ad,h.au]
  constructor
  · ring
  constructor <;> ring

theorem cube_pair (h : Triple q b a c d) (x : V) :
    q b (three q b a c d x) = -q b x ∧
    q a (three q b a c d x) = -q a x ∧
    q c (three q b a c d x) = -q c x ∧
    q d (three q b a c d x) = -q d x := by
  rw [cube h]
  simp only [leaves,value,map_add,map_smul,smul_eq_mul,
    h.symm a b,h.symm c b,h.symm d b,h.symm c a,h.symm d a,h.symm d c,
    h.bb,h.ba,h.bc,h.bd,h.aa,h.cc,h.dd,h.ac,h.ad,h.cd]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem cube_inv (h : Triple q b a c d) :
    Function.Involutive (three q b a c d) := by
  intro x
  obtain ⟨hb,ha,hc,hd⟩ := cube_pair h x
  rw [cube h]
  unfold leaves value
  rw [hb,ha,hc,hd,cube h]
  unfold leaves value
  module

theorem outer_pair (h : Four q b a u c d) (x : V) :
    q a (three q b u c d x) = 2*q (axis b a u c d) x - q a x := by
  rw [cube h.right]
  simp only [axis, map_add, LinearMap.add_apply, leaves,value,map_smul,smul_eq_mul,
    h.au,h.left.ac,h.left.ad,h.left.symm a b,h.left.ba]
  ring

def step (q : Form V) (e w x : V) :=
  x + q e x • w + (2*q e x - q w x) • e

theorem product (h : Four q b a u c d) (x : V) :
    three q b a c d (three q b u c d x) = step q (axis b a u c d) (a-u) x := by
  obtain ⟨hb,_,hc,hd⟩ := cube_pair h.right x
  rw [cube h.left]
  unfold leaves value
  rw [hb,hc,hd,outer_pair h x,cube h.right]
  simp only [step,axis,value,leaves,map_add,map_sub,
             LinearMap.add_apply, LinearMap.sub_apply]
  module

end StarKernel
