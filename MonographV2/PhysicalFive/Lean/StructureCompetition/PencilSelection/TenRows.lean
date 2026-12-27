module

public import StructureCompetition.PencilSelection.RecoveryRows

/-!
# A polynomial inverse for the ten head rows

PAIR-OBSTRUCTION.md (7a). Include the coefficient of the second
column in the degree-24 readout. This is the only recovered parameter
that changes when adding a multiple of the monic twenty.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure TenRows where
  f22 : ℝ
  f21 : ℝ
  f19 : ℝ
  f20 : ℝ
  g18 : ℝ
  g17 : ℝ
  g15 : ℝ
  f18 : ℝ
  f17 : ℝ
  f15 : ℝ

structure BasisData where
  s : ℝ
  t : ℝ
  k : ℝ
  j : ℝ
  u : ℝ
  v : ℝ
  w : ℝ
  a : ℝ
  b : ℝ
  c : ℝ

def tenRows (F G : ℝ[X]) : TenRows :=
  ⟨F.coeff 22,F.coeff 21,F.coeff 19,F.coeff 20,G.coeff 18,G.coeff 17,G.coeff 15,
    F.coeff 18,F.coeff 17,F.coeff 15⟩

def BasisData.encode (D : BasisData) : TenRows :=
  ⟨2*D.s,2*D.t,2*D.k+2*D.s*D.t,D.j+D.s^2,D.s+D.u,D.t+D.v,
   D.k+D.w+D.s*D.v+D.t*D.u,2*D.a+D.t^2+D.j*(D.s+D.u),
   2*D.b+2*D.s*D.k+D.j*(D.t+D.v),
   2*D.c+2*D.s*D.b+2*D.t*D.a+D.j*(D.k+D.w+D.s*D.v+D.t*D.u)⟩

def TenRows.decode (r : TenRows) : BasisData :=
  let s := r.f22/2
  let t := r.f21/2
  let k := (r.f19-2*s*t)/2
  let j := r.f20-s^2
  let u := r.g18-s
  let v := r.g17-t
  let w := r.g15-k-s*v-t*u
  let a := (r.f18-t^2-j*(s+u))/2
  let b := (r.f17-2*s*k-j*(t+v))/2
  let c := (r.f15-2*s*b-2*t*a-j*(k+w+s*v+t*u))/2
  ⟨s,t,k,j,u,v,w,a,b,c⟩

theorem BasisData.decode_encode (D : BasisData) : D.encode.decode = D := by
  cases D
  simp only [BasisData.encode,TenRows.decode]
  congr 1 <;> ring

theorem TenRows.encode_decode (r : TenRows) : r.decode.encode = r := by
  cases r
  simp only [BasisData.encode,TenRows.decode]
  congr 1 <;> ring

def basisRows (H T : ℝ[X]) (j : ℝ) : BasisData :=
  ⟨T.coeff 10,T.coeff 9,T.coeff 7,j,H.coeff 6,H.coeff 5,H.coeff 3,
    T.coeff 6,T.coeff 5,T.coeff 3⟩

def BasisData.octic (D : BasisData) : ℝ[X] :=
  X^8+C D.u*X^6+C D.v*X^5+C D.w*X^3

def BasisData.twelve (D : BasisData) : ℝ[X] :=
  X^12+C D.s*X^10+C D.t*X^9+C D.k*X^7+C D.a*X^6+C D.b*X^5+C D.c*X^3

def recoveredH (f g : ℝ[X]) := (tenRows f g).decode.octic
def recoveredT (f g : ℝ[X]) := (tenRows f g).decode.twelve
abbrev recoveredSpace (f g : ℝ[X]) := basisSpace (recoveredH f g) (recoveredT f g)

end
end StructureCompetition.PencilSelection
