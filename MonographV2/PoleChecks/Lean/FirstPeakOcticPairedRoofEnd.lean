import FirstPeakOcticPairedRoofRead
import FirstPeakOcticUnitEnd
import FirstPeakOcticDeepEnd

/-! The mixed high equation allows both x charts. When its quadratic coefficient survives and neither auxiliary column survives, two true quotient rows determine the independent constant projectively. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

variable {q : Point K} {j : K}

def Incident (q : Point K) (j : K) : Prop :=
  (j=q.x*(120*q.a*q.b+q.n) ∧ rep0 q=0) ∨
    (120*q.a*q.b+q.n=0 ∧ j= -6*(20*q.b^3*q.P+q.b*q.Q+20*q.a^3*q.L))

def Highest (q : Point K) (j : K) : Prop :=
  120*q.a*q.b+q.n≠0 → q.P=0 → q.Q=0 → q.L=0 → j=0 →
    ∃ u v : K, (v≠0 ∨ u≠0) ∧
      -40*q.a*v+(u+2*v)*q.f=0 ∧ -40*q.b*v+(u+2*v)*q.g=0 ∧
      600*q.a*q.b*v-120*q.a*q.b*u+(q.a*q.g+q.b*q.f)*(3*u-34*v)+
        2*q.f*q.g*v+(-u+5*v/3)*q.n=0

omit [CharZero K] in
theorem Incident.swap (h : Incident q j) (p : q.P=0) (b : q.Q=0) :
    Incident (mirror q) j := by
  rcases h with ⟨e,g⟩|⟨e,g⟩
  · left
    unfold rep0 at g
    rw [p,b] at g
    constructor
    · simp only [mirror];linear_combination e
    simp only [rep0,mirror]
    linear_combination g
  right
  rw [p,b] at g
  constructor
  · simp only [mirror];linear_combination e
  simp only [mirror]
  linear_combination g

omit [CharZero K] in
theorem Highest.swap (h : Highest q j) (p : q.P=0) (b : q.Q=0) :
    Highest (mirror q) j := by
  intro r l _ _ k
  have a : 120*q.a*q.b+q.n≠0 := by
    intro e
    apply r
    simp only [mirror];linear_combination e
  obtain ⟨u,v,m,f,g,eq⟩ := h a p b l k
  refine ⟨u,v,m,g,f,?_⟩
  simp only [mirror]
  linear_combination eq

theorem Incident.read (h : Incident q j) (l : q.L=0) :
    Head q.a q.f q.b q.g q.n j q.P q.Q := by
  rcases h with ⟨e,g⟩|⟨e,g⟩
  · refine .inl ⟨q.x,e,?_⟩
    unfold rep0 at g
    rw [l] at g
    unfold H T
    linear_combination g/54
  rw [l,mul_zero,add_zero] at g
  exact .inr ⟨e,g⟩

theorem Highest.from_rows (u v : K) (live : v≠0 ∨ u≠0)
    (e : Incident q j)
    (a : rep1 (atU q u v)=0) (b : rep2 (atU q u v)=0) (c : rep3 (atU q u v)=0) :
    Highest q j := by
  intro r p t l z
  obtain ⟨m,_⟩ := e.resolve_right (fun h => r h.1)
  have x := (mul_eq_zero.mp (m.symm.trans z)).resolve_right r
  refine ⟨u,v,live,?_,?_,?_⟩
  · simp only [rep1,atU,p,t,x] at a
    linear_combination a/54
  · simp only [rep2,atU,l,x] at b
    linear_combination b/54
  simp only [rep3,atU,p,t,l,x] at c
  linear_combination c/54

#print axioms Incident.swap
#print axioms Highest.swap
#print axioms Incident.read
#print axioms Highest.from_rows
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! The seven homogeneous equations are closed under reflection whenever the two original columns and the triangular remainder coefficient vanish. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

variable {q : Point K} {z l k d j : K}
def FaceRows (q : Point K) (z l k d j : K) : Prop := ∀ i, roof q z l k d j i=0

omit [CharZero K] in
theorem FaceRows.swap (t : FaceRows q z l k d j) (p : q.P=0) (r : q.Q=0) (g : q.Z=0) :
    FaceRows (mirror q) z l k d j := by
  intro i
  fin_cases i
  · have e : roof4 q z l k d j=0 := t 0
    change roof4 (mirror q) z l k d j=0
    simp only [roof4,mirror,p,r] at e ⊢
    linear_combination e
  · have e : roof6 q z l k d=0 := t 2
    change roof5 (mirror q) z l k d=0
    simp only [roof6,roof5,mirror] at e ⊢
    linear_combination e
  · have e : roof5 q z l k d=0 := t 1
    change roof6 (mirror q) z l k d=0
    simp only [roof5,roof6,mirror,p,r] at e ⊢
    linear_combination e
  · have e : roof7 q z l k d j=0 := t 3
    change roof7 (mirror q) z l k d j=0
    simp only [roof7,mirror,p,r] at e ⊢
    linear_combination e
  · have e : roof9 q z l k d=0 := t 5
    change roof8 (mirror q) z l k d=0
    simp only [roof9,roof8,mirror] at e ⊢
    linear_combination e
  · have e : roof8 q z l k d=0 := t 4
    change roof9 (mirror q) z l k d=0
    simp only [roof8,roof9,mirror,p,r] at e ⊢
    linear_combination e
  · have e : roof10 q z l k d j=0 := t 6
    change roof10 (mirror q) z l k d j=0
    simp only [roof10,mirror,p,r,g] at e ⊢
    linear_combination e

theorem Highest.read (t : Highest q j) (m : j=0) (l : q.L=0)
    (h : H q.a q.b q.n≠0) (p : q.P=0) (r : q.Q=0) :
    q.g=0 ∨ ∃ u : K, -40*q.b+(u+2)*q.g=0 ∧
      600*q.a*q.b-120*q.a*q.b*u+(q.a*q.g+q.b*q.f)*(3*u-34)+
        2*q.f*q.g+(-u+5/3)*q.n=0 := by
  obtain ⟨u,v,e,_,b,c⟩ := t h p r l m
  rcases eq_or_ne v 0 with z|z
  · left
    rw [z,mul_zero,mul_zero,add_zero,zero_add] at b
    exact (mul_eq_zero.mp b).resolve_left (e.resolve_left (not_not.mpr z))
  right
  refine ⟨u/v,?_,?_⟩
  · apply mul_left_cancel₀ z
    rw [mul_zero]
    linear_combination (norm := (field_simp;ring)) b
  apply mul_left_cancel₀ z
  rw [mul_zero]
  linear_combination (norm := (field_simp;ring)) c

#print axioms FaceRows.swap
#print axioms Highest.read
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual

/-! Read the two finite displacement faces, and obtain the vanishing column criterion on the remaining large-constant face. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
set_option maxHeartbeats 3800000
set_option maxRecDepth 40000
variable {K : Type} [Field K] [CharZero K]

namespace Paired

set_option maxHeartbeats 14500000
variable {q : Point K} {j d : K}
    (a : Axes q.a q.f q.s q.b q.g q.r q.n q.P q.Q) (l : q.L=0)
include a l

theorem FaceRows.short (t : FaceRows q 0 1 1 d j) (e : Incident q j) : False := by
  have e0 : roof4 q 0 1 1 d j=0 := t 0
  unfold roof4 at e0
  rw [l] at e0
  have e1 : roof5 q 0 1 1 d=0 := t 1
  unfold roof5 at e1
  have e2 : roof6 q 0 1 1 d=0 := t 2
  unfold roof6 at e2
  rw [l] at e2
  have e3 : roof7 q 0 1 1 d j=0 := t 3
  unfold roof7 at e3
  rw [l] at e3
  have e4 : roof8 q 0 1 1 d=0 := t 4
  unfold roof8 at e4
  have e5 : roof9 q 0 1 1 d=0 := t 5
  unfold roof9 at e5
  rw [l] at e5
  have e6 : roof10 q 0 1 1 d j=0 := t 6
  unfold roof10 at e6
  rw [l] at e6
  apply Residual.small (d:=d) a (e.read l)
  · linear_combination e0/54
  · linear_combination e1/54
  · linear_combination e2/54
  · unfold H T
    linear_combination e3/54
  · linear_combination e4/54
  · linear_combination e5/54
  · linear_combination e6/54

theorem FaceRows.tall (t : FaceRows q 1 0 1 d j) (e : Incident q j)
    (nz : d≠0) (h : Highest q j) : False := by
  have e0 : roof4 q 1 0 1 d j=0 := t 0
  unfold roof4 at e0
  rw [l] at e0
  have e1 : roof5 q 1 0 1 d=0 := t 1
  unfold roof5 at e1
  have e2 : roof6 q 1 0 1 d=0 := t 2
  unfold roof6 at e2
  rw [l] at e2
  have e3 : roof7 q 1 0 1 d j=0 := t 3
  unfold roof7 at e3
  rw [l] at e3
  have e4 : roof8 q 1 0 1 d=0 := t 4
  unfold roof8 at e4
  have e5 : roof9 q 1 0 1 d=0 := t 5
  unfold roof9 at e5
  rw [l] at e5
  have e6 : roof10 q 1 0 1 d j=0 := t 6
  unfold roof10 at e6
  rw [l] at e6
  have j0 : j=0 := by
    apply mul_right_cancel₀ nz
    rw [zero_mul]
    linear_combination -e0/18
  apply Residual.unit a (e.read l) nz
  · linear_combination e0/54
  · linear_combination e1/54
  · linear_combination e2/54
  · unfold H T
    linear_combination e3/54
  · linear_combination e4/54
  · linear_combination e5/54
  · unfold H T
    linear_combination e6/54
  exact h.read j0 l

theorem FaceRows.far (t : FaceRows q 1 0 0 1 j) :
    q.b≠0 ∧ q.a≠0 ∧ q.f=0 ∧ q.g=0 ∧ q.r=0 ∧ q.s=0 ∧ j=0 ∧
      q.P=0 ∧ q.Q=0 ∧ q.n= -120*q.a*q.b := by
  have e0 : roof4 q 1 0 0 1 j=0 := t 0
  unfold roof4 at e0
  rw [l] at e0
  have e1 : roof5 q 1 0 0 1=0 := t 1
  unfold roof5 at e1
  have e2 : roof6 q 1 0 0 1=0 := t 2
  unfold roof6 at e2
  rw [l] at e2
  have e3 : roof7 q 1 0 0 1 j=0 := t 3
  unfold roof7 at e3
  rw [l] at e3
  have e4 : roof8 q 1 0 0 1=0 := t 4
  unfold roof8 at e4
  have e5 : roof9 q 1 0 0 1=0 := t 5
  unfold roof9 at e5
  rw [l] at e5
  have e6 : roof10 q 1 0 0 1 j=0 := t 6
  unfold roof10 at e6
  rw [l] at e6
  apply Residual.deep_face a
  · linear_combination e0/54
  · linear_combination e1/54
  · linear_combination e2/54
  · unfold H T
    linear_combination e3/54
  · linear_combination e4/54
  · linear_combination e5/54
  · unfold H T
    linear_combination e6/54

#print axioms FaceRows.short
#print axioms FaceRows.tall
#print axioms FaceRows.far
end Paired
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual
