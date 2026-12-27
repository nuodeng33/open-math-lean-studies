import FirstPoleFreeVal
import FirstPoleFreeLinearLimit

/-! Comparison in a single common scale for the first odd direction. The final scalar is bounded using either the fifth remainder or the tenth row, so there is no division by a vanishing residue. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Tail
open IsLocalRing Semilinear Polynomial OrderedB BRowBridge StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 6100000
set_option maxRecDepth 20000


namespace Quartic
variable {K : Type} [Field K]

namespace Linear
section
variable [CharZero K]
theorem homogeneous {L E u v f j p r a b : K} (n : L≠0)
    (full : E≠0 ∨ v≠0)
    (hp : p= -4*L*u/3) (hj : j= -2*(E*L))
    (hd : j-p= -8*f/3) (hv : f=64*v/9)
    (hr : r=L*u/8+(-10*f+80*v-2*j-p)/6-3*(E*L)/8-E*L)
    (ha : a= -7*L*u/3+E*L/3)
    (hb : b=(8*u-8*E/3)*L)
    (split : (b=0 ∧ a=16*r/3) ∨ (v=0 ∧ ∃ c : K,
      r=9*b/64-c ∧ a=16*r/3+b/3-4*c/3)) : False := by
  have ne : E≠0 := by
    intro zero
    have nz := full.resolve_left (not_not.mpr zero)
    have e := split.resolve_right (fun h => nz h.1)
    have q := (mul_eq_zero.mp (hb.symm.trans e.1)).resolve_right n
    have u0 : u=0 := by linear_combination q/8+zero/3
    rw [zero] at hj
    rw [u0] at hp
    apply nz
    linear_combination 27*(hd-hj+hp)/512-9*hv/64
  apply mul_ne_zero ne n
  have eq : (E*L)*(u/E)=L*u := by
    rw [mul_comm E, mul_assoc, mul_div_cancel₀ _ ne]
  refine refined (u:=u/E) (v:=v) (f:=f) (j:=j) (p:=p) (r:=r) (a:=a) (b:=b)
    ?_ hj hd hv ?_ ?_ ?_ split
  · linear_combination hp+4*eq/3
  · linear_combination hr-eq/8
  · linear_combination ha+7*eq/3
  linear_combination hb-8*eq

#print axioms homogeneous
end

section
namespace Data
variable {w : Data K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)] {L U G : ResidueField A} {ρ : K}
variable (r : w.Equations) (l : w.Limits A L U G) (s : w.Scale A ρ)
def topF (w : Data K) (ρ : K) := w.B*w.f/(w.e*ρ)
def topJ (w : Data K) (ρ : K) := w.B*(w.j-w.p+8*w.f)/(w.e*ρ)
def topG (w : Data K) (ρ : K) := w.aux ρ*(w.B*w.g)

include r l s in
theorem quotients :
    let E := red A (w.e/ρ)
    let v := red A (w.v/ρ)
    let u := red A (w.aux ρ)
    let f := 64*v/9
    let p := -4*L*u/3
    let j := -2*(E*L)
    reads A (w.topF ρ) (L*u/8+(-10*f+80*v-2*j-p)/6-3*(E*L)/8-E*L) ∧
    reads A (w.topJ ρ) (-7*L*u/3+E*L/3) ∧
    reads A (w.topG ρ) (8*u-8*E/3) := by
  intro E v u f p j
  obtain ⟨hl,f0,p0,j0,_⟩ := reduced r l s
  have e0 := reads.of_le s.e
  have u0 := reads.of_le hl
  have z0 := tiny_scale l s
  have v0 := reads.of_le s.v
  have six : (6:ℕ)≠0 := by decide
  constructor
  · have b := (((neg_read ((natural (A:=A) 10).mul f0)).add
        ((natural (A:=A) 80).mul v0)).sub j0.twice).sub p0
    have a := ((neg_read (u0.mul l.k)).add
      ((div_nat b 6 six).add (z0.mul (reads.of_le l.i)))).add (e0.mul l.m)
    convert a using 1
    · unfold topF aux
      rw [r.sixth]
      norm_num
      field_simp [l.ne,s.nonzero]
    dsimp only [E,v,u,f,p,j]
    norm_num
    ring
  constructor
  · convert (u0.mul l.b).add (e0.mul l.c) using 1
    · unfold topJ aux
      rw [r.third]
      field_simp [l.ne,s.nonzero]
    dsimp only [E,u]
    ring
  convert (e0.mul l.d).add (u0.mul l.a) using 1
  · unfold topG aux
    have h : w.z/(w.e*ρ)*(w.B*w.g)=w.z*w.B*w.g/(w.e*ρ) := by ring
    rw [h,r.fifth]
    field_simp [l.ne,s.nonzero]
  dsimp only [E,u]
  ring

#print axioms quotients
end Data
end

section
namespace Data
variable {w : Data K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)] {L U G : ResidueField A} {ρ : K}
variable (r : w.Equations) (l : w.Limits A L U G) (s : w.Scale A ρ)
include r l s

theorem top_nonzero (v : red A (w.v/ρ)≠0) :
    red A (w.topG ρ)=0 ∧ red A (w.topJ ρ)=16*red A (w.topF ρ)/3 := by
  obtain ⟨_,f,p,j,hd⟩ := reduced r l s
  obtain ⟨f0,j0,g0⟩ := quotients r l s
  have nf : 64*red A (w.v/ρ)/9≠0 := div_ne_zero (mul_ne_zero (by norm_num) v) (by norm_num)
  have a : w.topG ρ*(w.f/ρ)=w.z/ρ*w.topF ρ*w.g := by
    unfold topG topF aux
    ring
  have b : w.topJ ρ*(w.f/ρ)=w.topF ρ*(w.j/ρ-w.p/ρ+8*(w.f/ρ)) := by
    unfold topJ topF
    ring
  have u := ((reads.of_le g0.1).mul f).2
  have t := (((tiny_scale l s).mul f0).mul l.g).2
  rw [a,t,zero_mul,zero_mul] at u
  refine ⟨(mul_eq_zero.mp u.symm).resolve_right nf,?_⟩
  have y := ((reads.of_le j0.1).mul f).2
  have e := ((reads.of_le f0.1).mul ((j.sub p).add ((show reads A (8:K) 8 from natural 8).mul f))).2
  rw [b,e,hd] at y
  apply mul_right_cancel₀ nf
  norm_num at y
  linear_combination -y

#print axioms top_nonzero
end Data
end

section
namespace Data
variable {w : Data K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)] {L U G : ResidueField A} {ρ : K}
variable (r : w.Equations) (l : w.Limits A L U G) (s : w.Scale A ρ)
include r l s

theorem top_zero_data (v : red A (w.v/ρ)=0) :
    red A (w.topG ρ)≠0 ∧ A.valuation w.z=A.valuation (w.e^2) := by
  obtain ⟨u,_,_,_,hd⟩ := reduced r l s
  have ef := s.full.resolve_right (not_not.mpr v)
  have eq : red A (w.aux ρ)=3*red A (w.e/ρ)/2 := by
    rw [v] at hd
    apply mul_left_cancel₀ l.nL
    linear_combination 3*hd/4
  have nz : red A (w.aux ρ)≠0 :=
    eq.trans_ne (div_ne_zero (mul_ne_zero (by norm_num) ef) two_ne_zero)
  constructor
  · have z := (quotients r l s).2.2.2
    rw [eq] at z
    rw [z,show 8*(3*red A (w.e/ρ)/2)-8*red A (w.e/ρ)/3=28*red A (w.e/ρ)/3 by ring]
    exact div_ne_zero (mul_ne_zero (by norm_num) ef) (by norm_num)
  have a := val_unit (reads.of_le u) nz
  have b := val_unit (reads.of_le s.e) ef
  rw [map_div₀] at b
  have e : A.valuation w.e=A.valuation ρ := by
    simpa only [one_mul] using (div_eq_iff (A.valuation.ne_zero_iff.mpr s.nonzero)).mp b
  rw [aux,map_div₀] at a
  have t := (div_eq_iff (A.valuation.ne_zero_iff.mpr (mul_ne_zero l.ne s.nonzero))).mp a
  rw [one_mul,map_mul,←e] at t
  rw [t,pow_two,map_mul]

theorem read_tenth (v : red A (w.v/ρ)=0) : reads A (w.f/w.z) (9*G*L/64-U) := by
  obtain ⟨n,vz⟩ := top_zero_data r l s v
  obtain ⟨f0,_,g0⟩ := quotients r l s
  have m : A.valuation (w.f/w.z)≤1 := by
    have eq : w.topG ρ*(w.f/w.z)=w.topF ρ*w.g := by
      unfold topG topF aux
      field_simp [l.nz,l.ne,s.nonzero]
    have a := f0.mul l.g
    rw [←eq] at a
    exact drop_factor a (reads.of_le g0.1) n
  have eq : w.v/w.z*(w.d*w.d)=w.f/w.z-w.r := by
    rw [r.tenth]
    field_simp [l.nz]
    ring
  have a := (reads.of_le m).sub l.r
  rw [←eq] at a
  have mn : (-8/3:ResidueField A)≠0 := by norm_num
  have b := drop_right a (l.d.mul l.d) (mul_ne_zero mn mn)
  rw [map_div₀] at b
  have h := pos_of_ne_zero (A.valuation.ne_zero_iff.mpr l.nz)
  have p : A.valuation w.v<A.valuation w.z := by
    rw [vz]
    apply l.parity
    rw [←vz]
    exact (div_le_one₀ h).mp b
  have c : A.valuation (w.v/w.z)<1 := by
    rw [map_div₀]
    exact (div_lt_one₀ h).mpr p
  have out := ((reads.of_lt c).mul (l.d.mul l.d)).add l.r
  rwa [eq,sub_add_cancel,zero_mul,zero_add] at out

#print axioms top_zero_data
#print axioms read_tenth
end Data
end

section
namespace Data
variable {w : Data K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)] {L U G : ResidueField A} {ρ : K}
variable (r : w.Equations) (l : w.Limits A L U G) (s : w.Scale A ρ)
include r l s

theorem top_zero (v : red A (w.v/ρ)=0) :
    ∃ C0 : ResidueField A,
      red A (w.topF ρ)=9*(red A (w.topG ρ)*L)/64-C0 ∧
      red A (w.topJ ρ)=16*red A (w.topF ρ)/3+red A (w.topG ρ)*L/3-4*C0/3 := by
  have f := read_tenth r l s v
  obtain ⟨f0,_,g0⟩ := quotients r l s
  let D := w.aux ρ*w.B
  have ef : D*(w.f/w.z)=w.topF ρ := by
    unfold D topF aux
    field_simp [l.nz,l.ne,s.nonzero]
  have eg : D*w.g=w.topG ρ := by unfold D topG;rw [mul_assoc]
  have ej : D*((w.R+8)*(w.f/w.z)+w.s)=w.topJ ρ := by
    unfold D topJ aux
    rw [r.seventh]
    field_simp [l.nz,l.ne,s.nonzero]
    ring
  have hd : A.valuation D≤1 := by
    by_cases z : G=0
    · rw [←ef] at f0
      apply drop_right f0 f
      rw [z,mul_zero,zero_mul,zero_div,zero_sub,neg_ne_zero]
      exact l.nU
    rw [←eg] at g0
    exact drop_right g0 l.g z
  have y := reads.of_le hd
  have e := (y.mul f).2
  have a := (y.mul l.g).2
  have b := (y.mul (((l.R.add (show reads A (8:K) 8 from natural 8)).mul f).add l.s)).2
  rw [ef] at e
  rw [eg] at a
  rw [ej] at b
  norm_num at b
  refine ⟨red A D*U,?_,?_⟩
  · rw [e,a]
    ring
  rw [b,e,a]
  ring

#print axioms top_zero
end Data
end

section
namespace Data
variable {w : Data K} {A : ValuationSubring K}
variable [CharZero K] [CharZero (ResidueField A)] {L U G : ResidueField A} {ρ : K}
variable (r : w.Equations) (l : w.Limits A L U G) (s : w.Scale A ρ)
include r l

theorem impossible : False := by
  obtain ⟨ρ,g⟩ := choose l.ne A
  obtain ⟨_,_,_,_,hd⟩ := reduced r l g
  obtain ⟨ff,yy,bb⟩ := quotients r l g
  apply homogeneous (p:= -4*L*red A (w.aux ρ)/3) (j:= -2*(red A (w.e/ρ)*L))
    (u:=red A (w.aux ρ)) (f:=64*red A (w.v/ρ)/9)
    (r:=red A (w.topF ρ)) (a:=red A (w.topJ ρ)) (b:=red A (w.topG ρ)*L)
    l.nL g.full rfl rfl hd rfl ff.2 yy.2 (congrArg (· * L) bb.2)
  by_cases a : red A (w.v/ρ)=0
  · exact Or.inr ⟨a,top_zero r l g a⟩
  obtain ⟨b,c⟩ := top_nonzero r l g a
  exact Or.inl ⟨by rw [b,zero_mul],c⟩

#print axioms impossible
end Data
end

end Linear
end Quartic
end
end MultiplicationBudget.BReflection.GeometricMass.Tail
