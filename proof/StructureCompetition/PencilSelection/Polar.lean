module

public import StructureCompetition.PencilSelection.Crossing

/-!
# Surjectivity of the polar product

PARALLEL-REPAIR.md §1 and POLAR-CUBIC.md §1. Write the quartic
coefficients of the two inputs as δw and 1/w. A single scalar
equation then crosses zero transversely even when p = 0.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Filter Topology
noncomputable section

structure Quad where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

structure Rows where
  p : ℝ
  i : ℝ
  j : ℝ
  x : ℝ
  y : ℝ
  z : ℝ

def polar (u v h : ℝ) (A B : Quad) : Rows :=
  ⟨A.a*B.a,A.a*B.c+B.a*A.c,A.a*B.d+B.a*A.d,
   A.b*B.c+B.b*A.c-u*A.b*B.b,A.b*B.d+B.b*A.d-v*A.b*B.b,
   A.c*B.d+B.c*A.d-h*A.b*B.b⟩

def polarDen (K : Rows) (w t : ℝ) := 1-K.p*t*w^2
def polarX (K : Rows) (u w t : ℝ) := (K.x+u*t-w*t*K.i)*w
def polarY (K : Rows) (v w t : ℝ) := (K.y+v*t-w*t*K.j)*w

def polarEq (K : Rows) (u v h : ℝ) (s : ℝ × ℝ) : ℝ :=
  let D := polarDen K s.1 s.2
  let X := polarX K u s.1 s.2
  let Y := polarY K v s.1 s.2
  (K.z+h*s.2)*D^2 - D*(X*K.j+Y*K.i) + 2*K.p*X*Y

variable (K : Rows) (u v h : ℝ)

theorem solve_polar (hh : h ≠ 0) :
    ∃ w > (0:ℝ), ∃ t, polarEq K u v h (w,t) = 0 ∧ polarDen K w t ≠ 0 := by
  let r := -K.z/h
  have hr : h*r+K.z = 0 := by unfold r; field_simp; ring
  have ha (y : ℝ) : polarEq K u v h (0,y) = h*y+K.z := by
    simp [polarEq,polarDen,polarX,polarY,add_comm]
  have hc : Continuous (polarEq K u v h) := by
    unfold polarEq polarX polarY polarDen
    fun_prop
  have hd : Continuous (fun p : ℝ × ℝ => polarDen K p.1 p.2) := by
    unfold polarDen
    fun_prop
  exact positive_crossing (G := fun p => polarDen K p.1 p.2 ≠ 0)
    hh hr ha (Eventually.of_forall fun _ => hc.continuousAt)
    (hd.continuousAt.eventually_ne (by simp [polarDen]))

theorem polar_surjective (hh : h ≠ 0) :
    ∃ A B : Quad, A.a = 1 ∧ polar u v h A B = K := by
  obtain ⟨w,hw,t,he,hd⟩ := solve_polar K u v h hh
  let D := polarDen K w t
  let b := polarX K u w t / D
  let c := polarY K v w t / D
  let A : Quad := ⟨1,t*w,b,c⟩
  let B : Quad := ⟨K.p,1/w,K.i-K.p*b,K.j-K.p*c⟩
  have hd' : D ≠ 0 := hd
  have hx : t*w*(K.i-K.p*b)+1/w*b-u*(t*w)*(1/w) = K.x := by
    unfold b
    field_simp
    unfold D polarDen polarX
    ring
  have hy : t*w*(K.j-K.p*c)+1/w*c-v*(t*w)*(1/w) = K.y := by
    unfold c
    field_simp
    unfold D polarDen polarY
    ring
  have hz : b*(K.j-K.p*c)+(K.i-K.p*b)*c-h*(t*w)*(1/w) = K.z := by
    rw [show h*(t*w)*(1/w) = h*t by field_simp]
    change (K.z+h*t)*D^2 - D*(polarX K u w t*K.j + polarY K v w t*K.i) +
      2*K.p*polarX K u w t*polarY K v w t = 0 at he
    unfold b c
    field_simp
    linear_combination -he
  refine ⟨A,B,rfl,?_⟩
  simp only [polar,A,B,hx,hy,hz,one_mul,sub_add_cancel]

end
end StructureCompetition.PencilSelection
