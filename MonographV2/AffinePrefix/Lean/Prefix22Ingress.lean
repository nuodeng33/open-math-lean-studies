import Prefix22Raw
import PrefixTwentyPolynomial
noncomputable section
open Polynomial StructureCompetition.PrefixFamilies
namespace MF25.Prefix22
abbrev Poly := Polynomial ℝ
def point (θ : Parameters) (W R : Poly) : Pt := ⟨![θ.u,θ.v,θ.w],W.coeff,R.coeff⟩

theorem Hcoeff (W : Poly) (e : ℝ) (i : ℕ) (hi : 0 < i) :
    (C 2*W*(C (1/2:ℝ)*X+C e)).coeff i = W.coeff (i-1)+2*e*W.coeff i := by
  have two : C (2:ℝ)*C (1/2:ℝ) = 1 := by rw [←map_mul];norm_num
  have eq : C 2*W*(C (1/2:ℝ)*X+C e)=W*X^1+C 2*(C e*W) := by
    rw [mul_add,show C 2 * W * (C (1/2:ℝ)*X)=(C 2*C (1/2:ℝ))*(W*X) by ring,two];ring
  rw [eq,coeff_add,coeff_mul_X_pow',ite_eq_left (show 1 ≤ i by omega),coeff_C_mul,coeff_C_mul]
  ring

theorem arm_repr {n : Poly} (m : n.Monic) (d : n.natDegree=6) (zero : n.coeff 0=0) :
    n=PrefixTwenty.Arm.arm (n.coeff 5) (n.coeff 4) (n.coeff 3) (n.coeff 2) (n.coeff 1) := by
  have hd : n.coeff 6=1 := by rw [←d,m.coeff_natDegree]
  ext i
  by_cases hi : i ≤ 6
  · interval_cases i <;> norm_num [PrefixTwenty.Arm.arm,coeff_X_pow,coeff_X,zero,hd]
  rw [coeff_eq_zero_of_natDegree_lt (by omega : n.natDegree < i),
    coeff_eq_zero_of_natDegree_lt ((PrefixTwenty.Arm.arm_cap ..).trans_lt (by omega))]

theorem filter_raw {θ : Parameters} {Y W n D : Poly} {a : ℝ}
    (root : RootAtInfinity 11 Y W) (f : FilterData θ 11 Y W a n D) :
    Nonempty (Raw (point θ W (W^2-Y))) := by
  let p := point θ W (W^2-Y)
  let z := n.coeff 5
  let t := (a^2)⁻¹
  let y := n.coeff 4
  let l := n.coeff 3
  let b := n.coeff 2
  let c := n.coeff 1
  let J := shortComparison a Y W D n
  have zz : 0<t := by dsimp [t];exact inv_pos.mpr (sq_pos_of_ne_zero f.nz)
  have W10 : W.coeff 11=1 := by rw [←root.degree,root.monic.coeff_natDegree]
  obtain ⟨hn,hj⟩ := (tests_iff root (by decide) (by decide) f.rows).mp f.tests
  have mem : J∈space θ := (omit_square f.rows (by decide)).mp hj
  have hD := f.rows.eleven
  have nar : n=PrefixTwenty.Arm.arm z y l b c := arm_repr f.rows.unit f.rows.six f.zero
  have hr (i : ℕ) (hi : 0 < i) : J.coeff i=hh p z t i-(n^2).coeff i := by
    unfold J shortComparison
    rw [coeff_sub,coeff_add,coeff_C_mul,hD,Hcoeff _ _ _ hi]
    change _=t*(W^2-Y).coeff i+W.coeff (i-1)+(2*z-W.coeff 10)*W.coeff i - _
    dsimp only [z,t]
    ring
  have h3 := hr 3 (by decide)
  rw [nar,PrefixTwenty.Arm.sq3] at h3
  have h4 := hr 4 (by decide)
  rw [nar,PrefixTwenty.Arm.sq4] at h4
  have h5 := hr 5 (by decide)
  rw [nar,PrefixTwenty.Arm.sq5] at h5
  have h6 := hr 6 (by decide)
  rw [nar,PrefixTwenty.Arm.sq6] at h6
  have h7 := hr 7 (by decide)
  rw [nar,PrefixTwenty.Arm.sq7] at h7
  rw [coeff_eq_zero_of_natDegree_lt ((space_bound _ _ mem).trans_lt (by decide : 6<7))] at h7
  have h8 := hr 8 (by decide)
  rw [nar,PrefixTwenty.Arm.sq8] at h8
  rw [coeff_eq_zero_of_natDegree_lt ((space_bound _ _ mem).trans_lt (by decide : 6<8))] at h8
  have h9 := hr 9 (by decide)
  rw [nar,PrefixTwenty.Arm.sq9] at h9
  rw [coeff_eq_zero_of_natDegree_lt ((space_bound _ _ mem).trans_lt (by decide : 6<9))] at h9
  have h10 := hr 10 (by decide)
  rw [nar,PrefixTwenty.Arm.sq10] at h10
  rw [coeff_eq_zero_of_natDegree_lt ((space_bound _ _ mem).trans_lt (by decide : 6<10))] at h10
  have mid : l=u p*y+v p*z+w p := by
    have h := ((mem_space _).mp hn).2
    change l-θ.u*y-θ.v*z-θ.w*n.coeff 6=0 at h
    rw [←f.rows.six,f.rows.unit.coeff_natDegree] at h
    change l=θ.u*y+θ.v*z+θ.w
    linarith
  have ten : 2*y=2*Y0 p z+t*R p 10 := by
    change 0=t*R p 10+W.coeff 9+(2*z-W.coeff 10)*W.coeff 10-_ at h10
    change 2*y=2*((W.coeff 9+2*W.coeff 10*z-(W.coeff 10)^2-z^2)/2)+t*R p 10
    linear_combination h10
  have nine : t*L1 p z=P3 p z := by
    dsimp only [hh] at h9
    dsimp only [L1,P3,qa,qb,qc,Y0] at ten ⊢
    rw [mid] at h9
    linear_combination -h9 + (z+u p)*ten
  refine ⟨⟨z,t,y,l,b,c,zz,mid,ten,nine,?_,?_,?_⟩⟩
  · linear_combination h8
  · linear_combination h7
  have low := ((mem_space _).mp mem).2
  change J.coeff 3-u p*J.coeff 4-v p*J.coeff 5-w p*J.coeff 6=0 at low
  rw [h3,h4,h5,h6] at low
  linear_combination low

theorem run_raw {θ : Parameters} {Y W : Poly}
    (m : Y.Monic) (d : Y.natDegree=22) (root : RootAtInfinity 11 Y W)
    (neg : (W^2-Y).coeff 10<0) (run : runs θ 2 Y) :
    Nonempty (Raw (point θ W (W^2-Y))) := by
  obtain ⟨M,N,ds⟩ := (elimination θ (by omega) m).mp run
  have ha : N.coeff 6≠0 := by
    intro z
    obtain ⟨mm,_,_,dd,hn,_,hb⟩:=ds
    have eq : Y=M^2-N^2+(Y-(M^2-N^2)) := by ring
    obtain ⟨_,_,e⟩ := sextic_zero root mm (by omega) (by decide) (space_bound _ _ hn) (space_bound _ _ hb) eq z
    rw [e] at neg; exact (not_lt_of_ge (sq_nonneg _)) neg
  exact filter_raw root (ds.toFilter d root ha)
#print axioms run_raw
end MF25.Prefix22
