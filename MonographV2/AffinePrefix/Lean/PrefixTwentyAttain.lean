import PrefixTwentyRows
import PrefixTwentyPolynomial
noncomputable section
open Polynomial StructureCompetition.PrefixFamilies
namespace MF25.PrefixTwenty.Data
variable (s : Data) (x : ℝ)
def ar := Arm.arm (s.rz x) (s.ry x) (s.rl x) (s.rb x) (s.rc x)
def co := Arm.corr (s.rd1 x) (s.rd0 x)
def j := s.R + C 2*(s.W*s.co x)+(s.co x)^2-(s.ar x)^2
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
theorem ar_space : s.ar x ∈ space s.θ := by
  apply (mem_space _).mpr
  refine ⟨Arm.arm_cap ..,?_⟩
  norm_num [missing,ar,Arm.arm,coeff_X_pow,coeff_X]; unfold rl; ring
theorem ar_zero : (s.ar x).coeff 0=0 := by norm_num [ar,Arm.arm,coeff_X_pow]
theorem coeffJ3 : (s.j x).coeff 3=s.r3 x := by
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc3,Arm.sq3]
  norm_num [r3,rhs];ring
theorem coeffJ4 : (s.j x).coeff 4=s.r4 x := by
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc4,Arm.sq4]
  norm_num [r4,rhs];ring
theorem coeffJ5 : (s.j x).coeff 5=s.r5 x := by
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc5,Arm.sq5]
  norm_num [r5,rhs];ring
theorem coeffJ6 : (s.j x).coeff 6=s.r6 x := by
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc6,Arm.sq6]
  norm_num [r6,rhs];ring
theorem coeffJ7 : (s.j x).coeff 7=0 := by
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc7,Arm.sq7]
  norm_num [rc,rhs];ring
theorem coeffJ8 : (s.j x).coeff 8=0 := by
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc8,Arm.sq8]
  norm_num [rb,rhs];ring
theorem coeffJ9 (hx : x≠0) : (s.j x).coeff 9=0 := by
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc9,Arm.sq9]
  have h := s.row9 x hx
  dsimp only [Data.h] at h
  norm_num [rd1,rd0,rl,Data.h] <;> linear_combination -h
theorem coeffJ10 (m : s.W.Monic) (d : s.W.natDegree=10) (r : s.R.natDegree<10) : (s.j x).coeff 10=0 := by
  have h10 : s.W.coeff 10=1 := by rw [←d,m.coeff_natDegree]
  have hw : ∀ j, 10<j → s.W.coeff j=0 := fun _ hj => coeff_eq_zero_of_natDegree_lt (d.trans_lt hj)
  have hr : ∀ j, 10≤j → s.R.coeff j=0 := fun _ hj => coeff_eq_zero_of_natDegree_lt (r.trans_le hj)
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc10,Arm.sq10]
  simp (disch := decide) [hr,hw,h10,rd1,rd0,Data.h] <;> ring
theorem coeffJ11 (m : s.W.Monic) (d : s.W.natDegree=10) (r : s.R.natDegree<10) : (s.j x).coeff 11=0 := by
  have h10 : s.W.coeff 10=1 := by rw [←d,m.coeff_natDegree]
  have hw : ∀ j, 10<j → s.W.coeff j=0 := fun _ hj => coeff_eq_zero_of_natDegree_lt (d.trans_lt hj)
  have hr : ∀ j, 10≤j → s.R.coeff j=0 := fun _ hj => coeff_eq_zero_of_natDegree_lt (r.trans_le hj)
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc11,Arm.sq11]
  simp (disch := decide) [hr,hw,h10,rd1,rd0,Data.h] <;> ring
theorem coeffJ12 (m : s.W.Monic) (d : s.W.natDegree=10) (r : s.R.natDegree<10) : (s.j x).coeff 12=0 := by
  have h10 : s.W.coeff 10=1 := by rw [←d,m.coeff_natDegree]
  have hw : ∀ j, 10<j → s.W.coeff j=0 := fun _ hj => coeff_eq_zero_of_natDegree_lt (d.trans_lt hj)
  have hr : ∀ j, 10≤j → s.R.coeff j=0 := fun _ hj => coeff_eq_zero_of_natDegree_lt (r.trans_le hj)
  rw [j,coeff_sub,coeff_add,coeff_add,coeff_C_mul,co,ar,Arm.cross _ _ _ _ (by decide),Arm.dc12,Arm.sq12]
  simp (disch := decide) [hr,hw,h10,rd1,rd0,Data.h] <;> ring

theorem exact_generic (Y : P) (rr : s.R=s.W^2-Y) (root : RootAtInfinity 10 Y s.W)
    (dim : Y.natDegree=20) (mon : Y.Monic) (hd : s.delta ≠ 0)
    (ha : s.h/2-5*s.θ.u/4 ≠ 0) (hp : s.pole ≠ 0) : runs s.θ 2 Y := by
  obtain ⟨x,hx,zero⟩:=s.legal_rows hd ha hp
  have r : s.R.natDegree<10 := rr ▸ root.error
  have w := root.degree
  have d : (s.co x).natDegree≤2 := Arm.corr_cap ..
  have n : (s.ar x).natDegree≤6 := Arm.arm_cap ..
  have cap : (s.j x).natDegree ≤ 12 := by
    unfold j
    apply (natDegree_sub_le ..).trans
    apply max_le
    · apply (natDegree_add_le ..).trans; apply max_le
      · apply (natDegree_add_le ..).trans; apply max_le (by omega)
        exact (natDegree_C_mul_le ..).trans ((natDegree_mul_le ..).trans (by omega))
      · rw [natDegree_pow]; omega
    · rw [natDegree_pow];omega
  have hJ : s.j x ∈ space s.θ := by
    apply (mem_space _).mpr
    constructor
    · by_contra! h
      have top : (s.j x).coeff (s.j x).natDegree=0 := by
        generalize hI : (s.j x).natDegree=i at h cap ⊢
        interval_cases i
        · exact s.coeffJ7 x
        · exact s.coeffJ8 x
        · exact s.coeffJ9 x hx
        · exact s.coeffJ10 x root.monic w r
        · exact s.coeffJ11 x root.monic w r
        · exact s.coeffJ12 x root.monic w r
      have z := leadingCoeff_eq_zero.mp top
      simp [z] at h
    · change (s.j x).coeff 3 - s.θ.u*(s.j x).coeff 4 - s.θ.v*(s.j x).coeff 5 - s.θ.w*(s.j x).coeff 6=0
      rw [s.coeffJ3 x,s.coeffJ4 x,s.coeffJ5 x,s.coeffJ6 x]; exact zero
  apply (elimination _ (by omega) mon).mpr
  have short : (s.co x).natDegree < s.W.natDegree := by omega
  have deg := (natDegree_add_eq_left_of_natDegree_lt short).trans w
  refine ⟨s.W+s.co x,s.ar x, root.monic.add_of_left (degree_lt_degree short),by omega,
    by omega, by omega, s.ar_space x,s.ar_zero x,?_⟩
  have eq : Y - ((s.W+s.co x)^2-(s.ar x)^2)= -s.j x := by
    have hh : C (2:ℝ)=(2:P) := by rw [show (2:ℝ)=1+1 by norm_num,map_add,map_one];ring
    rw [j,rr,hh];ring
  rw [eq]; exact (space s.θ).neg_mem hJ
#print axioms exact_generic
end MF25.PrefixTwenty.Data
