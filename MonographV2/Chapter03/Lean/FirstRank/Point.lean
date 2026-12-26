import PencilTwist.Upper
import StagesB.Scale
import Mathlib.Tactic.FinCases

namespace MultiplicationBudget.BReflection.FirstRank
open Matrix
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 130000

open StagesB
variable {R S : Type} [CommRing R] [CommRing S]

/-- The 21 fixed coordinates and the nine odd variables remaining
after the highest odd output solves the tenth. -/
structure Point (R : Type) where
  A : R
  K : R
  B : R
  M : R
  C1 : R
  N : R
  C0 : R
  I : R
  p : R
  a : R
  J : R
  L : R
  q : R
  b : R
  r : R
  s : R
  t : R
  g : R
  u2 : R
  u1 : R
  u0 : R
  m : R
  y : R
  f : R
  h : R
  j : R
  w : R
  x : R
  o : R
  rho : R

def source (z : AffineB.Labels R) : Point R where
  A := z 21
  K := z 23
  B := z 1
  M := z 4
  C1 := z 22
  N := z 24
  C0 := z 0
  I := z 3
  p := z 7
  a := z 5
  J := z 25
  L := z 2
  q := z 26
  b := z 6
  r := z 9
  s := z 27
  t := z 8
  g := z 10
  u2 := z 12
  u1 := z 28
  u0 := z 11
  m := z 15
  y := z 16
  f := z 17
  h := z 29
  j := z 14
  w := z 30
  x := z 18
  o := z 19
  rho := z 20

def evenIndex (i : Fin 16) : Fin 31 := ⟨2*i.val,by omega⟩
def oddIndex (i : Fin 15) : Fin 31 := ⟨2*i.val+1,by omega⟩

def frame (z : Point R) : AffineB.Labels R :=
  ![z.C0, z.B, z.L, z.I, z.M, z.a, z.b, z.p, z.t, z.r, z.g, z.u0, z.u2, 0, 0, 0, 0, 0, 0, 0, 0, z.A, z.C1, z.K, z.N, z.J, z.q, z.s, z.u1, 0, 0]

def fixed (z : Point R) (i : Fin 16) := G₀ (frame z) (evenIndex i)

def liftPoint (φ : R →+* S) (z : Point R) : Point S where
  A := φ z.A
  K := φ z.K
  B := φ z.B
  M := φ z.M
  C1 := φ z.C1
  N := φ z.N
  C0 := φ z.C0
  I := φ z.I
  p := φ z.p
  a := φ z.a
  J := φ z.J
  L := φ z.L
  q := φ z.q
  b := φ z.b
  r := φ z.r
  s := φ z.s
  t := φ z.t
  g := φ z.g
  u2 := φ z.u2
  u1 := φ z.u1
  u0 := φ z.u0
  m := φ z.m
  y := φ z.y
  f := φ z.f
  h := φ z.h
  j := φ z.j
  w := φ z.w
  x := φ z.x
  o := φ z.o
  rho := φ z.rho

def projective (z : Point R) (c : R) : Point R where
  A := z.A
  K := z.K
  B := z.B
  M := z.M
  C1 := z.C1
  N := z.N
  C0 := z.C0
  I := z.I
  p := z.p
  a := z.a
  J := z.J
  L := z.L
  q := z.q
  b := z.b
  r := z.r
  s := z.s
  t := z.t
  g := z.g
  u2 := z.u2
  u1 := z.u1
  u0 := z.u0
  m := z.m*c
  y := z.y*c
  f := z.f*c
  h := z.h*c
  j := z.j*c
  w := z.w*c
  x := z.x*c
  o := z.o*c
  rho := z.rho*c

def weighted (z : Point R) (c : R) : Point R where
  A := z.A*c^1
  K := z.K*c^1
  B := z.B*c^2
  M := z.M*c^2
  C1 := z.C1*c^3
  N := z.N*c^3
  C0 := z.C0*c^4
  I := z.I*c^4
  p := z.p*c^4
  a := z.a*c^2
  J := z.J*c^5
  L := z.L*c^6
  q := z.q*c^5
  b := z.b*c^6
  r := z.r*c^8
  s := z.s*c^9
  t := z.t*c^10
  g := z.g*c^12
  u2 := z.u2
  u1 := z.u1
  u0 := z.u0
  m := z.m
  y := z.y*c^2
  f := z.f*c^4
  h := z.h*c^1
  j := z.j*c^2
  w := z.w*c^3
  x := z.x*c^4
  o := z.o*c^8
  rho := z.rho*c^14

theorem fixed_projective (z : Point R) (c : R) : fixed (projective z c) = fixed z := rfl

theorem even_value (x : AffineB.Labels R) (i : Fin 16) :
    OrderedB.values (AffineB.F (scale src₁ 0 x)) (evenIndex i) = G₀ x (evenIndex i) := by
  have hd : dst₁ (evenIndex i)%2=0 := by unfold dst₁ evenIndex; dsimp;omega
  rw [deformation₁,at_zero₁,scale,hd,pow_zero,mul_one]

theorem fixed_source (x : AffineB.Labels R) :
    fixed (source x) = fun i => G₀ x (evenIndex i) := by
  have hf : scale src₁ 0 (frame (source x)) = scale src₁ 0 x := by
    funext i
    fin_cases i <;> simp [scale,src₁,color,frame,source]
  funext i
  rw [fixed,←even_value,←even_value x,hf]

theorem frame_natural (φ : R →+* S) (z : Point R) : φ ∘ frame z = frame (liftPoint φ z) := by
  funext i
  fin_cases i <;> simp [frame,liftPoint]

theorem fixed_natural (φ : R →+* S) (z : Point R) : φ ∘ fixed z = fixed (liftPoint φ z) := by
  funext i
  exact (congrFun (map_G φ (frame z)) (evenIndex i)).trans
    (congrArg (fun t => G₀ t (evenIndex i)) (frame_natural φ z))

theorem fixed_mem {T : Type} [SetLike T R] [SubringClass T R] (U : T) (z : Point R)
    (hf : ∀ i, frame z i ∈ U) (i : Fin 16) : fixed z i ∈ U := by
  let x : AffineB.Labels U := fun j => ⟨frame z j,hf j⟩
  have he := congrFun (map_G (SubringClass.subtype U) x) (evenIndex i)
  have hx : (G₀ x (evenIndex i)).val = fixed z i := he
  rw [←hx]
  exact (G₀ x (evenIndex i)).property

def row0 (z : Point R) : R :=
  z.C0^2*z.a*z.f + 2*z.C0*z.L*z.a*z.j + 2*z.C0*z.L*z.f + z.C0*z.L*z.x + z.C0*z.b*z.f + z.L^2*z.j + z.L*z.b*z.j + z.L*z.o + z.f*z.t + z.g*z.j + z.rho

def row1 (z : Point R) : R :=
  z.C0^2*z.a*z.w + 2*z.C0*z.C1*z.a*z.f + 2*z.C0*z.J*z.a*z.j + 2*z.C0*z.J*z.f + z.C0*z.J*z.x + 2*z.C0*z.L*z.a*z.h + 2*z.C0*z.L*z.w + z.C0*z.b*z.w + z.C0*z.f*z.q + 2*z.C1*z.L*z.a*z.j + 2*z.C1*z.L*z.f + z.C1*z.L*z.x + z.C1*z.b*z.f + 2*z.J*z.L*z.j + z.J*z.b*z.j + z.J*z.o + z.L^2*z.h + z.L*z.b*z.h + z.L*z.j*z.q + z.f*z.s + z.g*z.h + z.t*z.w

def row2 (z : Point R) : R :=
  2*z.B*z.C0*z.a*z.f + 2*z.B*z.L*z.a*z.j + 2*z.B*z.L*z.f + z.B*z.L*z.x + z.B*z.b*z.f + z.C0^2*z.a*z.y + 2*z.C0*z.C1*z.a*z.w + 2*z.C0*z.I*z.a*z.j + 2*z.C0*z.I*z.f + z.C0*z.I*z.x + 2*z.C0*z.J*z.a*z.h + 2*z.C0*z.J*z.w - 4*z.C0*z.L*z.a*z.m + 2*z.C0*z.L*z.y + z.C0*z.b*z.y + z.C0*z.f*z.p + z.C0*z.q*z.w + z.C1^2*z.a*z.f + 2*z.C1*z.J*z.a*z.j + 2*z.C1*z.J*z.f + z.C1*z.J*z.x + 2*z.C1*z.L*z.a*z.h + 2*z.C1*z.L*z.w + z.C1*z.b*z.w + z.C1*z.f*z.q + 2*z.I*z.L*z.j + z.I*z.b*z.j + z.I*z.o + z.J^2*z.j + 2*z.J*z.L*z.h + z.J*z.b*z.h + z.J*z.j*z.q - 2*z.L^2*z.m - 2*z.L*z.b*z.m + z.L*z.h*z.q + z.L*z.j*z.p + z.f*z.r - 2*z.g*z.m + z.s*z.w + z.t*z.y

def row3 (z : Point R) : R :=
  5*z.A*z.C0^2*z.a*z.m + 10*z.A*z.C0*z.L*z.m + 2*z.A*z.C0*z.a*z.f + 5*z.A*z.C0*z.b*z.m + 2*z.A*z.L*z.a*z.j + 2*z.A*z.L*z.f + z.A*z.L*z.x + z.A*z.b*z.f + 5*z.A*z.m*z.t + 2*z.B*z.C0*z.a*z.w + 2*z.B*z.C1*z.a*z.f + 2*z.B*z.J*z.a*z.j + 2*z.B*z.J*z.f + z.B*z.J*z.x + 2*z.B*z.L*z.a*z.h + 2*z.B*z.L*z.w + z.B*z.b*z.w + z.B*z.f*z.q - 2*z.C0^2*z.K*z.a*z.m + z.C0^2*z.a*z.h + 2*z.C0*z.C1*z.a*z.y + 2*z.C0*z.I*z.a*z.h + 2*z.C0*z.I*z.w - 4*z.C0*z.J*z.a*z.m + 2*z.C0*z.J*z.y - 4*z.C0*z.K*z.L*z.m - 2*z.C0*z.K*z.b*z.m + 2*z.C0*z.L*z.h + 2*z.C0*z.N*z.a*z.j + 2*z.C0*z.N*z.f + z.C0*z.N*z.x + z.C0*z.b*z.h + z.C0*z.p*z.w + z.C0*z.q*z.y + z.C1^2*z.a*z.w + 2*z.C1*z.I*z.a*z.j + 2*z.C1*z.I*z.f + z.C1*z.I*z.x + 2*z.C1*z.J*z.a*z.h + 2*z.C1*z.J*z.w - 4*z.C1*z.L*z.a*z.m + 2*z.C1*z.L*z.y + z.C1*z.b*z.y + z.C1*z.f*z.p + z.C1*z.q*z.w + 2*z.I*z.J*z.j + 2*z.I*z.L*z.h + z.I*z.b*z.h + z.I*z.j*z.q + z.J^2*z.h - 4*z.J*z.L*z.m - 2*z.J*z.b*z.m + z.J*z.h*z.q + z.J*z.j*z.p - 2*z.K*z.m*z.t + 2*z.L*z.N*z.j + z.L*z.h*z.p - 2*z.L*z.m*z.q + z.N*z.b*z.j + z.N*z.o + z.h*z.t + z.r*z.w + z.s*z.y

def row4 (z : Point R) : R :=
  10*z.A*z.C0*z.C1*z.a*z.m + 10*z.A*z.C0*z.J*z.m + 2*z.A*z.C0*z.a*z.w + 5*z.A*z.C0*z.m*z.q + 10*z.A*z.C1*z.L*z.m + 2*z.A*z.C1*z.a*z.f + 5*z.A*z.C1*z.b*z.m + 2*z.A*z.J*z.a*z.j + 2*z.A*z.J*z.f + z.A*z.J*z.x + 2*z.A*z.L*z.a*z.h + 2*z.A*z.L*z.w + z.A*z.b*z.w + z.A*z.f*z.q + 5*z.A*z.m*z.s + z.B^2*z.a*z.f + 2*z.B*z.C0*z.a*z.y + 2*z.B*z.C1*z.a*z.w + 2*z.B*z.I*z.a*z.j + 2*z.B*z.I*z.f + z.B*z.I*z.x + 2*z.B*z.J*z.a*z.h + 2*z.B*z.J*z.w - 4*z.B*z.L*z.a*z.m + 2*z.B*z.L*z.y + z.B*z.b*z.y + z.B*z.f*z.p + z.B*z.q*z.w + z.C0^2*z.a*z.m - 4*z.C0*z.C1*z.K*z.a*z.m + 2*z.C0*z.C1*z.a*z.h - 4*z.C0*z.I*z.a*z.m + 2*z.C0*z.I*z.y - 4*z.C0*z.J*z.K*z.m + 2*z.C0*z.J*z.h - 2*z.C0*z.K*z.m*z.q + 2*z.C0*z.L*z.m + 2*z.C0*z.M*z.a*z.j + 2*z.C0*z.M*z.f + z.C0*z.M*z.x + 2*z.C0*z.N*z.a*z.h + 2*z.C0*z.N*z.w + 2*z.C0*z.a*z.f + z.C0*z.b*z.m + z.C0*z.h*z.q + z.C0*z.p*z.y + z.C1^2*z.a*z.y + 2*z.C1*z.I*z.a*z.h + 2*z.C1*z.I*z.w - 4*z.C1*z.J*z.a*z.m + 2*z.C1*z.J*z.y - 4*z.C1*z.K*z.L*z.m - 2*z.C1*z.K*z.b*z.m + 2*z.C1*z.L*z.h + 2*z.C1*z.N*z.a*z.j + 2*z.C1*z.N*z.f + z.C1*z.N*z.x + z.C1*z.b*z.h + z.C1*z.p*z.w + z.C1*z.q*z.y + z.I^2*z.j + 2*z.I*z.J*z.h - 4*z.I*z.L*z.m - 2*z.I*z.b*z.m + z.I*z.h*z.q + z.I*z.j*z.p - 2*z.J^2*z.m + 2*z.J*z.N*z.j + z.J*z.h*z.p - 2*z.J*z.m*z.q - 2*z.K*z.m*z.s + 2*z.L*z.M*z.j + 2*z.L*z.N*z.h + 2*z.L*z.a*z.j + 2*z.L*z.f - 2*z.L*z.m*z.p + z.L*z.x + z.M*z.b*z.j + z.M*z.o + z.N*z.b*z.h + z.N*z.j*z.q + z.b*z.f + z.h*z.s + z.m*z.t + z.r*z.y

def row5 (z : Point R) : R :=
  10*z.A*z.B*z.C0*z.a*z.m + 10*z.A*z.B*z.L*z.m + 2*z.A*z.B*z.a*z.f + 5*z.A*z.B*z.b*z.m + 10*z.A*z.C0*z.I*z.m + 2*z.A*z.C0*z.a*z.y + 5*z.A*z.C0*z.m*z.p + 5*z.A*z.C1^2*z.a*z.m + 10*z.A*z.C1*z.J*z.m + 2*z.A*z.C1*z.a*z.w + 5*z.A*z.C1*z.m*z.q + 2*z.A*z.I*z.a*z.j + 2*z.A*z.I*z.f + z.A*z.I*z.x + 2*z.A*z.J*z.a*z.h + 2*z.A*z.J*z.w - 4*z.A*z.L*z.a*z.m + 2*z.A*z.L*z.y + z.A*z.b*z.y + z.A*z.f*z.p + 5*z.A*z.m*z.r + z.A*z.q*z.w + z.B^2*z.a*z.w - 4*z.B*z.C0*z.K*z.a*z.m + 2*z.B*z.C0*z.a*z.h + 2*z.B*z.C1*z.a*z.y + 2*z.B*z.I*z.a*z.h + 2*z.B*z.I*z.w - 4*z.B*z.J*z.a*z.m + 2*z.B*z.J*z.y - 4*z.B*z.K*z.L*z.m - 2*z.B*z.K*z.b*z.m + 2*z.B*z.L*z.h + 2*z.B*z.N*z.a*z.j + 2*z.B*z.N*z.f + z.B*z.N*z.x + z.B*z.b*z.h + z.B*z.p*z.w + z.B*z.q*z.y + 2*z.C0*z.C1*z.a*z.m - 4*z.C0*z.I*z.K*z.m + 2*z.C0*z.I*z.h + 2*z.C0*z.J*z.m + 2*z.C0*z.K*z.a*z.j + 2*z.C0*z.K*z.f - 2*z.C0*z.K*z.m*z.p + z.C0*z.K*z.x + 2*z.C0*z.M*z.a*z.h + 2*z.C0*z.M*z.w - 4*z.C0*z.N*z.a*z.m + 2*z.C0*z.N*z.y + 2*z.C0*z.a*z.w + z.C0*z.h*z.p + z.C0*z.m*z.q - 2*z.C1^2*z.K*z.a*z.m + z.C1^2*z.a*z.h - 4*z.C1*z.I*z.a*z.m + 2*z.C1*z.I*z.y - 4*z.C1*z.J*z.K*z.m + 2*z.C1*z.J*z.h - 2*z.C1*z.K*z.m*z.q + 2*z.C1*z.L*z.m + 2*z.C1*z.M*z.a*z.j + 2*z.C1*z.M*z.f + z.C1*z.M*z.x + 2*z.C1*z.N*z.a*z.h + 2*z.C1*z.N*z.w + 2*z.C1*z.a*z.f + z.C1*z.b*z.m + z.C1*z.h*z.q + z.C1*z.p*z.y + z.I^2*z.h - 4*z.I*z.J*z.m + 2*z.I*z.N*z.j + z.I*z.h*z.p - 2*z.I*z.m*z.q + 2*z.J*z.M*z.j + 2*z.J*z.N*z.h + 2*z.J*z.a*z.j + 2*z.J*z.f - 2*z.J*z.m*z.p + z.J*z.x + 2*z.K*z.L*z.j + z.K*z.b*z.j - 2*z.K*z.m*z.r + z.K*z.o + 2*z.L*z.M*z.h - 4*z.L*z.N*z.m + 2*z.L*z.a*z.h + 2*z.L*z.w + z.M*z.b*z.h + z.M*z.j*z.q - 2*z.N*z.b*z.m + z.N*z.h*z.q + z.N*z.j*z.p + z.b*z.w + z.f*z.q + z.h*z.r + z.m*z.s

def row6 (z : Point R) : R :=
  10*z.A^2*z.C0*z.a*z.m + 10*z.A^2*z.L*z.m + z.A^2*z.a*z.f + 5*z.A^2*z.b*z.m + 10*z.A*z.B*z.C1*z.a*z.m + 10*z.A*z.B*z.J*z.m + 2*z.A*z.B*z.a*z.w + 5*z.A*z.B*z.m*z.q - 4*z.A*z.C0*z.K*z.a*z.m + 10*z.A*z.C0*z.N*z.m + 2*z.A*z.C0*z.a*z.h + 10*z.A*z.C1*z.I*z.m + 2*z.A*z.C1*z.a*z.y + 5*z.A*z.C1*z.m*z.p + 2*z.A*z.I*z.a*z.h + 2*z.A*z.I*z.w - 4*z.A*z.J*z.a*z.m + 2*z.A*z.J*z.y - 4*z.A*z.K*z.L*z.m - 2*z.A*z.K*z.b*z.m + 2*z.A*z.L*z.h + 2*z.A*z.N*z.a*z.j + 2*z.A*z.N*z.f + z.A*z.N*z.x + z.A*z.b*z.h + z.A*z.p*z.w + z.A*z.q*z.y + z.B^2*z.a*z.y + 2*z.B*z.C0*z.a*z.m - 4*z.B*z.C1*z.K*z.a*z.m + 2*z.B*z.C1*z.a*z.h - 4*z.B*z.I*z.a*z.m + 2*z.B*z.I*z.y - 4*z.B*z.J*z.K*z.m + 2*z.B*z.J*z.h - 2*z.B*z.K*z.m*z.q + 2*z.B*z.L*z.m + 2*z.B*z.M*z.a*z.j + 2*z.B*z.M*z.f + z.B*z.M*z.x + 2*z.B*z.N*z.a*z.h + 2*z.B*z.N*z.w + 2*z.B*z.a*z.f + z.B*z.b*z.m + z.B*z.h*z.q + z.B*z.p*z.y + 2*z.C0*z.I*z.m - 4*z.C0*z.K*z.N*z.m + 2*z.C0*z.K*z.a*z.h + 2*z.C0*z.K*z.w - 4*z.C0*z.M*z.a*z.m + 2*z.C0*z.M*z.y + 2*z.C0*z.N*z.h + 2*z.C0*z.a*z.j + 2*z.C0*z.a*z.y + 2*z.C0*z.f + z.C0*z.m*z.p + z.C0*z.x + z.C1^2*z.a*z.m - 4*z.C1*z.I*z.K*z.m + 2*z.C1*z.I*z.h + 2*z.C1*z.J*z.m + 2*z.C1*z.K*z.a*z.j + 2*z.C1*z.K*z.f - 2*z.C1*z.K*z.m*z.p + z.C1*z.K*z.x + 2*z.C1*z.M*z.a*z.h + 2*z.C1*z.M*z.w - 4*z.C1*z.N*z.a*z.m + 2*z.C1*z.N*z.y + 2*z.C1*z.a*z.w + z.C1*z.h*z.p + z.C1*z.m*z.q - 2*z.I^2*z.m + 2*z.I*z.M*z.j + 2*z.I*z.N*z.h + 2*z.I*z.a*z.j + 2*z.I*z.f - 2*z.I*z.m*z.p + z.I*z.x + 2*z.J*z.K*z.j + 2*z.J*z.M*z.h - 4*z.J*z.N*z.m + 2*z.J*z.a*z.h + 2*z.J*z.w + 2*z.K*z.L*z.h + z.K*z.b*z.h + z.K*z.j*z.q - 4*z.L*z.M*z.m - 4*z.L*z.a*z.m + 2*z.L*z.j + 2*z.L*z.y - 2*z.M*z.b*z.m + z.M*z.h*z.q + z.M*z.j*z.p + z.N^2*z.j + z.N*z.h*z.p - 2*z.N*z.m*z.q + z.b*z.j + z.b*z.y + z.f*z.p + z.m*z.r + z.o + z.q*z.w

def row7 (z : Point R) : R :=
  10*z.A^2*z.C1*z.a*z.m + 10*z.A^2*z.J*z.m + z.A^2*z.a*z.w + 5*z.A^2*z.m*z.q + 5*z.A*z.B^2*z.a*z.m + 10*z.A*z.B*z.I*z.m + 2*z.A*z.B*z.a*z.y + 5*z.A*z.B*z.m*z.p + 10*z.A*z.C0*z.M*z.m + 12*z.A*z.C0*z.a*z.m - 4*z.A*z.C1*z.K*z.a*z.m + 10*z.A*z.C1*z.N*z.m + 2*z.A*z.C1*z.a*z.h - 4*z.A*z.I*z.a*z.m + 2*z.A*z.I*z.y - 4*z.A*z.J*z.K*z.m + 2*z.A*z.J*z.h - 2*z.A*z.K*z.m*z.q + 12*z.A*z.L*z.m + 2*z.A*z.M*z.a*z.j + 2*z.A*z.M*z.f + z.A*z.M*z.x + 2*z.A*z.N*z.a*z.h + 2*z.A*z.N*z.w + 2*z.A*z.a*z.f + 6*z.A*z.b*z.m + z.A*z.h*z.q + z.A*z.p*z.y - 2*z.B^2*z.K*z.a*z.m + z.B^2*z.a*z.h + 2*z.B*z.C1*z.a*z.m - 4*z.B*z.I*z.K*z.m + 2*z.B*z.I*z.h + 2*z.B*z.J*z.m + 2*z.B*z.K*z.a*z.j + 2*z.B*z.K*z.f - 2*z.B*z.K*z.m*z.p + z.B*z.K*z.x + 2*z.B*z.M*z.a*z.h + 2*z.B*z.M*z.w - 4*z.B*z.N*z.a*z.m + 2*z.B*z.N*z.y + 2*z.B*z.a*z.w + z.B*z.h*z.p + z.B*z.m*z.q - 4*z.C0*z.K*z.M*z.m - 8*z.C0*z.K*z.a*z.m + 2*z.C0*z.K*z.y + 2*z.C0*z.M*z.h + 2*z.C0*z.N*z.m + 4*z.C0*z.a*z.h + 2*z.C0*z.w + 2*z.C1*z.I*z.m - 4*z.C1*z.K*z.N*z.m + 2*z.C1*z.K*z.a*z.h + 2*z.C1*z.K*z.w - 4*z.C1*z.M*z.a*z.m + 2*z.C1*z.M*z.y + 2*z.C1*z.N*z.h + 2*z.C1*z.a*z.j + 2*z.C1*z.a*z.y + 2*z.C1*z.f + z.C1*z.m*z.p + z.C1*z.x + 2*z.I*z.K*z.j + 2*z.I*z.M*z.h - 4*z.I*z.N*z.m + 2*z.I*z.a*z.h + 2*z.I*z.w + 2*z.J*z.K*z.h - 4*z.J*z.M*z.m - 4*z.J*z.a*z.m + 2*z.J*z.j + 2*z.J*z.y - 8*z.K*z.L*z.m - 4*z.K*z.b*z.m + z.K*z.h*z.q + z.K*z.j*z.p + 4*z.L*z.h + 2*z.M*z.N*z.j + z.M*z.h*z.p - 2*z.M*z.m*z.q + z.N^2*z.h + 2*z.N*z.a*z.j + 2*z.N*z.f - 2*z.N*z.m*z.p + z.N*z.x + 2*z.b*z.h + z.j*z.q + z.p*z.w + z.q*z.y

def row8 (z : Point R) : R :=
  10*z.A^2*z.B*z.a*z.m + 10*z.A^2*z.I*z.m + z.A^2*z.a*z.y + 5*z.A^2*z.m*z.p - 4*z.A*z.B*z.K*z.a*z.m + 10*z.A*z.B*z.N*z.m + 2*z.A*z.B*z.a*z.h + 10*z.A*z.C0*z.K*z.m + 10*z.A*z.C1*z.M*z.m + 12*z.A*z.C1*z.a*z.m - 4*z.A*z.I*z.K*z.m + 2*z.A*z.I*z.h + 12*z.A*z.J*z.m + 2*z.A*z.K*z.a*z.j + 2*z.A*z.K*z.f - 2*z.A*z.K*z.m*z.p + z.A*z.K*z.x + 2*z.A*z.M*z.a*z.h + 2*z.A*z.M*z.w - 4*z.A*z.N*z.a*z.m + 2*z.A*z.N*z.y + 2*z.A*z.a*z.w + z.A*z.h*z.p + 6*z.A*z.m*z.q + z.B^2*z.a*z.m + 2*z.B*z.I*z.m - 4*z.B*z.K*z.N*z.m + 2*z.B*z.K*z.a*z.h + 2*z.B*z.K*z.w - 4*z.B*z.M*z.a*z.m + 2*z.B*z.M*z.y + 2*z.B*z.N*z.h + 2*z.B*z.a*z.j + 2*z.B*z.a*z.y + 2*z.B*z.f + z.B*z.m*z.p + z.B*z.x - 4*z.C0*z.K^2*z.m + 2*z.C0*z.K*z.h + 2*z.C0*z.M*z.m - 2*z.C0*z.a*z.m + 2*z.C0*z.y - 4*z.C1*z.K*z.M*z.m - 8*z.C1*z.K*z.a*z.m + 2*z.C1*z.K*z.y + 2*z.C1*z.M*z.h + 2*z.C1*z.N*z.m + 4*z.C1*z.a*z.h + 2*z.C1*z.w + 2*z.I*z.K*z.h - 4*z.I*z.M*z.m - 4*z.I*z.a*z.m + 2*z.I*z.j + 2*z.I*z.y - 8*z.J*z.K*z.m + 4*z.J*z.h + 2*z.K*z.N*z.j + z.K*z.h*z.p - 4*z.K*z.m*z.q - 2*z.L*z.m + z.M^2*z.j + 2*z.M*z.N*z.h + 2*z.M*z.a*z.j + 2*z.M*z.f - 2*z.M*z.m*z.p + z.M*z.x - 2*z.N^2*z.m + 2*z.N*z.a*z.h + 2*z.N*z.w + z.a*z.f - z.b*z.m + 2*z.h*z.q + z.j*z.p + z.p*z.y

def row9 (z : Point R) : R :=
  5*z.A^3*z.a*z.m - 2*z.A^2*z.K*z.a*z.m + 10*z.A^2*z.N*z.m + z.A^2*z.a*z.h + 10*z.A*z.B*z.M*z.m + 12*z.A*z.B*z.a*z.m + 10*z.A*z.C0*z.m + 10*z.A*z.C1*z.K*z.m + 12*z.A*z.I*z.m - 4*z.A*z.K*z.N*z.m + 2*z.A*z.K*z.a*z.h + 2*z.A*z.K*z.w - 4*z.A*z.M*z.a*z.m + 2*z.A*z.M*z.y + 2*z.A*z.N*z.h + 2*z.A*z.a*z.j + 2*z.A*z.a*z.y + 2*z.A*z.f + 6*z.A*z.m*z.p + z.A*z.x - 4*z.B*z.K*z.M*z.m - 8*z.B*z.K*z.a*z.m + 2*z.B*z.K*z.y + 2*z.B*z.M*z.h + 2*z.B*z.N*z.m + 4*z.B*z.a*z.h + 2*z.B*z.w - 2*z.C0*z.K*z.m + 2*z.C0*z.h - 4*z.C1*z.K^2*z.m + 2*z.C1*z.K*z.h + 2*z.C1*z.M*z.m - 2*z.C1*z.a*z.m + 2*z.C1*z.y - 8*z.I*z.K*z.m + 4*z.I*z.h - 2*z.J*z.m + 2*z.K*z.M*z.j + 2*z.K*z.N*z.h + 2*z.K*z.a*z.j + 2*z.K*z.f - 4*z.K*z.m*z.p + z.K*z.x + z.M^2*z.h - 4*z.M*z.N*z.m + 2*z.M*z.a*z.h + 2*z.M*z.w - 4*z.N*z.a*z.m + 2*z.N*z.j + 2*z.N*z.y + z.a*z.w + 2*z.h*z.p - z.m*z.q

def row10 (z : Point R) : R :=
  10*z.A^2*z.M*z.m + 11*z.A^2*z.a*z.m + 10*z.A*z.B*z.K*z.m + 10*z.A*z.C1*z.m - 4*z.A*z.K*z.M*z.m - 8*z.A*z.K*z.a*z.m + 2*z.A*z.K*z.y + 2*z.A*z.M*z.h + 12*z.A*z.N*z.m + 4*z.A*z.a*z.h + 2*z.A*z.w - 4*z.B*z.K^2*z.m + 2*z.B*z.K*z.h + 2*z.B*z.M*z.m - 2*z.B*z.a*z.m + 2*z.B*z.y + 2*z.C0*z.m - 2*z.C1*z.K*z.m + 2*z.C1*z.h - 2*z.I*z.m + z.K^2*z.j + 2*z.K*z.M*z.h - 8*z.K*z.N*z.m + 2*z.K*z.a*z.h + 2*z.K*z.w - 2*z.M^2*z.m - 4*z.M*z.a*z.m + 2*z.M*z.j + 2*z.M*z.y + 4*z.N*z.h + 2*z.a*z.j + z.a*z.y + 2*z.f - z.m*z.p + z.x

def row11 (z : Point R) : R :=
  10*z.A^2*z.K*z.m + 10*z.A*z.B*z.m - 4*z.A*z.K^2*z.m + 2*z.A*z.K*z.h + 12*z.A*z.M*z.m + 3*z.A*z.a*z.m + 2*z.A*z.y - 2*z.B*z.K*z.m + 2*z.B*z.h + 2*z.C1*z.m + z.K^2*z.h - 8*z.K*z.M*z.m - 6*z.K*z.a*z.m + 2*z.K*z.j + 2*z.K*z.y + 4*z.M*z.h - 2*z.N*z.m + 3*z.a*z.h + 2*z.w

def row12 (z : Point R) : R :=
  10*z.A^2*z.m + 8*z.A*z.K*z.m + 2*z.A*z.h + 2*z.B*z.m - 6*z.K^2*z.m + 4*z.K*z.h - 2*z.M*z.m - 3*z.a*z.m + z.j + 2*z.y

def row13 (z : Point R) : R :=
  12*z.A*z.m - 6*z.K*z.m + 3*z.h

/-- The complete odd equations below the leading output. -/
structure Kernel (z : Point R) : Prop where
  r13 : row13 z = 0
  r12 : row12 z = 0
  r11 : row11 z = 0
  r10 : row10 z = 0
  r9 : row9 z = 0
  r8 : row8 z = 0
  r7 : row7 z = 0
  r6 : row6 z = 0
  r5 : row5 z = 0
  r4 : row4 z = 0
  r3 : row3 z = 0
  r2 : row2 z = 0
  r1 : row1 z = 0
  r0 : row0 z = 0


#print axioms fixed_source
#print axioms fixed_mem

end
end MultiplicationBudget.BReflection.FirstRank
