import FirstPeakTenthTest
import FirstPeakSixBalance

/-! In the sixth chart the seventh corrected projection and the fifth coefficient force the normalized linear slot and the edge difference to vanish simultaneously. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing PencilTwist
namespace Tenth
open MF25.ReflectionSixthPacket Source Direction
namespace Rescaled
set_option maxHeartbeats 7800000
set_option maxRecDepth 62000
variable {R : Type} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem flat {d : Division R} (g : Good d) (sr : d.s=0) (rr : d.r^2=0) :
    seven d 0= -d.J+(d.A-2*d.k)*d.G+(d.B-2*d.l)*d.F+d.P-2*d.r*d.F := by
  have w : d.W.coeff 3=0 := g.hw.prev (by decide)
  have u := eleven d g.hv g.hw g.ht g.hl g.hp
  rw [sr,mul_zero,zero_mul] at u
  have e := expanded d g.hv g.hw g.hp
  have f (i : ℕ) (hi : i≤10) := Six.coeff_window g.hw.degree.le g.hl i hi
  rw [seven,nine,e 7 (by decide),e 9 (by decide),e 10 (by decide),u]
  norm_num [exactSlot,f 7 (by decide),f 9 (by decide),f 10 (by decide),
    g.hf,g.hg,g.hw.top,w,Six.divWindow,sr,rr,
    coeff_eq_zero_above g.hl (by decide : 6<8),coeff_eq_zero_above g.hl (by decide : 6<9)]
  simp only [Division.J,Division.A,Division.B,Division.k,Division.l]
  ring

omit [Nontrivial R] in
theorem flat_head {d : Division R} (g : Good d) (e : assemble d 0 1 0=0) (s : d.s=0)
    (r : d.r^2=0) (f : d.F=1) (j : d.J=0) (p : d.P=0) :
    d.r=0 ∧ d.B-2*d.l=0 := by
  have y : low d 0 1 0 (3*d.r-(d.B-2*d.l)) 5=0 := congrFun e 6
  simp only [low,zero_mul,one_mul,add_zero] at y
  have z : 1*seven d 0+0*d.N=0 := congrFun e 3
  have x := zero_s e
  rw [s,mul_zero] at x
  rw [flat g s r,j,f,p,←x] at z
  exact ⟨by linear_combination z-y,by linear_combination 3*z-2*y⟩

variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _
local notation "φ" => embed K
local notation "ε" => line K

theorem sixth {u : K} {w : RowInput K} (h : test u w 0 1 0)
    (x : w.x=0) (t : w.t=0) (v : w.u=0) (c : w.c=0) (s : w.s=0)
    (a : w.a=0) (f : w.f=1) : w.r=0 ∧ 3*u-8*w.b=0 := by
  let d := node w u 0
  obtain ⟨g,eq⟩ := assemble_test h x t v c
  rw [map_one,map_zero] at eq
  have sd : d.s=0 := by change φ w.s=0;rw [s,map_zero]
  have fd : d.F=1 := by change φ w.f=1;rw [f,map_one]
  have rd : d.r^2=0 := by change (ε*φ w.r)^2=0;rw [mul_pow,nil,zero_mul]
  have jd := (recover w u 0).2.1
  change d.J=ε*φ (J w.a u w.b w.d 0) at jd
  rw [a,J] at jd
  simp only [mul_zero,zero_mul,sub_zero,zero_div,map_zero] at jd
  have pd : d.P=0 := by change ε*φ 0=0;rw [map_zero,mul_zero]
  obtain ⟨r,k⟩ := flat_head g eq sd rd fd jd pd
  let y := headWord w.a u w.b w.d w.f w.g 0
  have j := (section_edges y (show y 0^(1+1)=0 from nil)).2.1
  change d.B-2*d.l=ε*(3*φ u-8*φ w.b) at j
  rw [k] at j
  refine ⟨detect _ r,detect _ ?_⟩
  rw [map_sub,map_mul,map_mul,map_ofNat,map_ofNat]
  exact j.symm

#print axioms flat
#print axioms flat_head
#print axioms sixth

variable [Algebra PencilField K] {A : ValuationSubring K}
    {Y : K[X]} {w : RowInput K} {o : K}

theorem sixth_direction (m : Active A Y w o) (h : Model A.valuation Y w)
    (hc : CenteredAtZero A.valuation) (a : A.valuation w.a<1) (b : A.valuation w.b<1)
    (f : w.f=1) (t : 1<A.valuation w.t) (small : size A.valuation w.s w.r≤A.valuation w.t) :
    let v := A.valuation
    let z := w.t⁻¹
    v (z*w.r)<v o ∧ v (3*Y.coeff 29-8*w.b)<v o ∧
    v o=max (v (Y.coeff 29)) (v w.g) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  let z := w.t⁻¹
  let y := snapshot A w o z
  obtain ⟨hs,hr⟩ := scaled_linear m h hc t small
  have l := Wide.lens_of (w:=w) t le_rfl (max_le_iff.mp small).1 (max_le_iff.mp small).2
  have vf : v w.f=1 := by rw [f,map_one]
  obtain ⟨q,s,_⟩ := Wide.sixth_thin h hc a b vf t l
  have hz : v z<1 := by unfold z;rw [map_inv₀];exact inv_lt_one_of_one_lt₀ t
  have tv := v.pos_iff.mp (zero_lt_one.trans t)
  have pv := v.pos_iff.mpr m.nz
  obtain ⟨p,hp,_⟩ := pivot m h hc
  have p0 : red A (entry Y w/o)=0 :=
    (reads.of_lt (by rw [map_div₀,div_lt_one₀ pv];exact (hp a).1 :
      v (entry Y w/o)<1)).2
  have j := extract m h hc (inv_mul_cancel₀ tv) hz hs hr
    (show v 1≤1 from (map_one v).le) q.le (one_mul _).symm
  rw [p0,red_one,(reads.of_lt q).2] at j
  have f0 : y.f=1 := by change red A w.f=1;rw [f,red_one]
  obtain ⟨r,k⟩ := sixth j rfl rfl rfl rfl (reads.of_lt s).2 (reads.of_lt a).2 f0
  have d : v (z*w.r/o)≤1 := by rw [map_div₀,div_le_one₀ pv];exact hr
  have r0 := (red_vanish d).mp r
  rw [map_div₀,div_lt_one₀ pv] at r0
  obtain ⟨i1,i2,_,_⟩ := Tenth.sizes m
  have tr := Tail.Quartic.triple (reads.of_le i1)
  have eight : reads A (8*(w.b/o)) (8*red A (w.b/o)) := by
    convert (reads.of_le i2).twice.twice.twice using 1 <;> ring
  change 3*red A (Y.coeff 29/o)-8*red A (w.b/o)=0 at k
  have j' := tr.sub eight
  rw [show 3*(Y.coeff 29/o)-8*(w.b/o)=(3*Y.coeff 29-8*w.b)/o by ring,k] at j'
  have strict := (red_vanish j'.1).mp j'.2
  rw [map_div₀,div_lt_one₀ pv] at strict
  refine ⟨r0,strict,le_antisymm ?_ (by rw [p];exact max_le_max le_rfl (le_max_right _ _))⟩
  by_contra! bad
  obtain ⟨low,lt⟩ := max_lt_iff.mp bad
  have m0 : red A (Y.coeff 29/o)=0 :=
    (reads.of_lt (by rw [map_div₀,div_lt_one₀ pv];exact low : v (Y.coeff 29/o)<1)).2
  rw [m0] at k
  have k0 : red A (w.b/o)=0 := by linear_combination -k/8
  have l0 := (red_vanish i2).mp k0
  rw [map_div₀,div_lt_one₀ pv] at l0
  exact p.le.not_gt (max_lt low (max_lt l0 lt))

#print axioms sixth_direction
end Rescaled
end Tenth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
