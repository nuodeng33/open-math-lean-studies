import FirstPeakThinFormal
import FirstPeakPoleLayerObservation

/-! The signed equations come from opposite evaluations of the same physical model. The multiplier x is kept fixed, even if it has a pole. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 104000
open Polynomial OrderedB BRowBridge Source Dilation
variable {K Γ : Type} [Field K] [CharZero K] [LinearOrderedCommGroupWithZero Γ]
    {ν : Valuation K Γ} {Y0 : K[X]} {w : RowInput K}

structure Link (v : ℕ → K) (Y0 : K[X]) (w : RowInput K) : Prop where
  ht : NormalB.target (labels v)=Y0
  hw : data v=stub w 0 0 (z.read v*w.s) (z.read v*w.r)
  hp : p.read v=entry Y0 w
  hz : z.read v*w.t=1
  hq : q.read v=(z.read v)^2*w.c
  hd : w.r=t.read v*w.s
  hs : w.s≠0
  hf : w.f=1

structure Constraints (v : ℕ → K) (u : K) : Prop where
  product : p.read v=u*measure v 0
  odd : measure v 2=u*(measure v 1-p.read v/2)
  low : ∀ i : Fin 11, 3≤ i.val → i.val≤9 → measure v i=0
  endrow : e.read v*u=1 → measure v 10=0

variable {v : ℕ → K}
theorem realize (h : Model ν Y0 w) (j : Link v Y0 w) : Constraints v w.x := by
  have k (i : Fin 11) : measure v i=Thin.system (Thin.input Y0 w (z.read v))
      (z.read v) (q.read v) (t.read v) (e.read v) i := by
    rw [measure,j.ht,j.hw,j.hp]
    rfl
  let d := Thin.input Y0 w (z.read v)
  have hn : d.H=hOf Y0 (sectionT Y0 w) := by
    rw [show d=Thin.input Y0 w (z.read v) from rfl,Thin.input,trial,original_prefix h.center]
    rfl
  have x0 : d.N=w.x*d.J := by
    rw [show d=Thin.input Y0 w (z.read v) from rfl,Thin.input,trial,original_prefix h.center]
    exact (sub_eq_zero.mp ((Constant.seventh_identity h.center w).symm.trans (congrFun h.solve 0))).symm
  constructor
  · rw [j.hp,k]
    change entry Y0 w=w.x*d.H
    rw [hn]
    exact (sectionT_ok h.center w).P11
  · rw [k,k,j.hp]
    change d.N=w.x*(d.J+algebraMap ℚ K (1/2)*entry Y0 w-entry Y0 w/2)
    rw [x0,map_div₀,map_one,map_ofNat]
    ring
  · intro i hi hk
    rw [k]
    exact Thin.exact_low h j.hz j.hq j.hs j.hd (e.read v) i hi hk
  intro f
  rw [k]
  exact Thin.exact_extra h j.hf f _

theorem data_values (v : ℕ → K) :
    data v=⟨1/8*(3*(v 0^2*v 42)-v 0*v 3),v 0^3*v 2*(1/8)*(3*v 1-v 0*v 4),
      v 5,1,v 0^3*v 2*v 6,0,0,0,0,v 0*v 8,v 0*v 8*(v 0^3*v 2*v 9)⟩ := by
  simp only [data,a,b,d,g,x,r,t,key,edge,u,o,Expr.read_mul,Expr.read_sub,num_read,
    sym_eq v 41 2 (by decide) (by decide),sym_eq v 2 1 (by decide) (by decide),
    sym_eq v 0 0 (by decide) (by decide),sym_eq v 1 3 (by decide) (by decide),
    sym_eq v 3 1 (by decide) (by decide),sym_eq v 4 0 (by decide) (by decide),
    sym_eq v 5 0 (by decide) (by decide),sym_eq v 7 1 (by decide) (by decide),
    sym_eq v 8 0 (by decide) (by decide)]
  norm_num

theorem scalar_values (v : ℕ → K) :
    p.read v=v 0^3*v 2*(v 0*v 7) ∧ z.read v=v 0^2*v 11 ∧
    t.read v=v 0^3*v 2*v 9 ∧ q.read v=v 0*v 10 ∧ e.read v=v 0*v 12 := by
  simp only [p,z,t,q,e,o,Expr.read_mul,sym_eq v 1 3 (by decide) (by decide),
    sym_eq v 6 1 (by decide) (by decide),sym_eq v 10 2 (by decide) (by decide),
    sym_eq v 8 0 (by decide) (by decide),sym_eq v 9 1 (by decide) (by decide),
    sym_eq v 11 1 (by decide) (by decide)]
  norm_num

def neg (v : ℕ → K) := plug v (-v 2)
omit [CharZero K] in
theorem opposite (v : ℕ → K) :
    NormalB.target (labels (neg v))=scale (-1) 32 (NormalB.target (labels v)) := by
  have n : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have a0 := Dilation.centered n (NormalB.target_top (labels v)) (by decide)
  rw [←NormalB.centered_series a0]
  apply congrArg NormalB.target
  funext j
  rw [OrderedB.values,exact_slot n 32 j.val (by omega),Source.coefficients]
  by_cases a0 : j.val=29
  · norm_num [labels,neg,plug,a0]
  have e0 : targetIndex j.val≠2 := by unfold targetIndex;split_ifs <;> omega
  by_cases b0 : j.val%2=0
  · rw [show 32-j.val=2*((32-j.val)/2) by omega,pow_mul]
    simp [labels,neg,plug,a0,b0,e0]
  rw [show 32-j.val=1+2*((31-j.val)/2) by omega,pow_add,pow_mul]
  simp [labels,neg,plug,a0,b0,e0]

theorem Link.negate (h : Centered Y0 32) (j : Link v Y0 w) :
    Link (neg v) (scale (-1) 32 Y0) (dilate (-1) w) := by
  have d0 : data (neg v)=dilate (-1) (data v) := by
    rw [data_values,data_values]
    norm_num [dilate,neg,plug]
  have z0 : z.read (neg v)=z.read v := by rw [(scalar_values _).2.1,(scalar_values v).2.1];rfl
  have q0 : q.read (neg v)=q.read v := by
    rw [(scalar_values _).2.2.2.1,(scalar_values v).2.2.2.1];rfl
  have p0 : p.read (neg v)= -p.read v := by
    rw [(scalar_values _).1,(scalar_values v).1]
    simp [neg,plug]
  have t0 : t.read (neg v)= -t.read v := by
    rw [(scalar_values _).2.2.1,(scalar_values v).2.2.1]
    simp [neg,plug]
  have n : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  constructor
  · rw [opposite,j.ht]
  · rw [d0,j.hw,z0]
    norm_num [dilate,stub]
  · rw [p0,j.hp,entry,entry,section_dilates n h,(big n (section_center _ _)).2,
      exact_slot n 20 11 (by decide)]
    norm_num
  · rw [z0];norm_num [dilate];exact j.hz
  · rw [q0,z0];norm_num [dilate];exact j.hq
  · rw [t0];norm_num [dilate,j.hd]
  · simpa [dilate] using j.hs
  norm_num [dilate,j.hf]

theorem both (h : Model ν Y0 w) (j : Link v Y0 w) :
    Constraints v w.x ∧ Constraints (neg v) w.x := by
  refine ⟨realize h j,?_⟩
  have y := realize (PolarLayer.Calc.reflected h) (j.negate h.center)
  norm_num [dilate] at y
  exact y

#print axioms realize
#print axioms data_values
#print axioms opposite
#print axioms Link.negate
#print axioms both
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
