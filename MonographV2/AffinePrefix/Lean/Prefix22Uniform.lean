import Prefix22Compact
noncomputable section
namespace MF25.Prefix22
def bounds (p : Pt) :=
  |qa p|<1 ∧ |qb p|<2 ∧ |qc p|<1 ∧ |R p 9-u p*R p 10|<2 ∧ R p 10 < -(1/2)
theorem bounds_open : IsOpen {p | bounds p} := by
  simp only [bounds,Set.ofPred_and]
  repeat' apply IsOpen.inter
  all_goals apply isOpen_lt _ continuous_const
  all_goals try simp only [qa,qb,qc]
  all_goals fun_prop

theorem tail {z a b c : ℝ} (hz : 5≤z) (ha : a≤1) (hb : b≤2) (hc : c≤1) :
    -z^3+a*z^2+b*z+c<0 := by
  have hp : 0≤z := by linarith
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg z),
    mul_nonneg (sub_nonneg.mpr hb) hp, mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg z),
    mul_nonneg (sub_nonneg.mpr hz) hp]
theorem zbound {p : Pt} (hp : bounds p) {z T : ℝ} (ht : bad p z T) :
    z∈Set.Icc (-5:ℝ) 5 := by
  obtain ⟨a,b,c,d,e⟩:=hp
  have A:=abs_lt.mp a; have B:=abs_lt.mp b; have C:=abs_lt.mp c
  have D:=abs_lt.mp d
  have sg := ht.1
  constructor
  · by_contra! hz
    have h := tail (z:=-z) (a:= -qa p) (b:=qb p) (c:= -qc p) (by linarith) (by linarith) B.2.le (by linarith)
    have hP : 0<P3 p z := by unfold P3;nlinarith
    have hL : L1 p z<0 := by unfold L1;nlinarith [mul_nonneg (show 0≤ -z-5 by linarith) (show 0≤ -R p 10-1/2 by linarith)]
    exact (not_lt_of_ge sg) (mul_neg_of_pos_of_neg hP hL)
  · by_contra! hz
    have hP := tail (z:=z) (a:=qa p) (b:=qb p) (c:=qc p) hz.le A.2.le B.2.le C.2.le
    have hL : 0<L1 p z := by unfold L1;nlinarith [mul_nonneg (show 0≤z-5 by linarith) (show 0≤ -R p 10-1/2 by linarith)]
    exact (not_lt_of_ge sg) (mul_neg_of_neg_of_pos hP hL)

abbrev Box := Set.Icc (-5:ℝ) 5 × Set.Icc (0:ℝ) 1
def graph : Set (Pt × Box) := {q | bad q.1 q.2.1 q.2.2}
set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
theorem graph_closed : IsClosed graph := by
  simp only [graph,bad,Set.ofPred_and]
  refine IsClosed.inter (isClosed_le continuous_const ?_) (IsClosed.inter (isClosed_eq ?_ ?_) (isClosed_eq ?_ continuous_const))
  all_goals simp only [P3,L1,F,qa,qb,qc,bn,cn,ln,yn,hn,Y0]; fun_prop

theorem joint_neighborhood :
    ∃ U : Set Pt, IsOpen U ∧ base∈U ∧
      ∀ p∈U, R p 10<0 ∧ ∀ z T : ℝ, T∈Set.Icc (0:ℝ) 1 → ¬bad p z T := by
  let E := Prod.fst '' graph
  have c : IsClosed E := isClosedMap_fst_of_compactSpace _ graph_closed
  refine ⟨{p | bounds p} ∩ Eᶜ,bounds_open.inter c.isOpen_compl,⟨?_,?_⟩,?_⟩
  · norm_num [bounds,qa,qb,qc,base,R,W,u,v,w]
  · rintro ⟨⟨p,⟨z,t⟩⟩,h,rfl⟩
    exact good_base z t t.property h
  rintro p ⟨hb,hE⟩
  refine ⟨lt_trans hb.2.2.2.2 (by norm_num),?_⟩
  intro z T hT hbad
  exact hE ⟨⟨p,⟨⟨z,zbound hb hbad⟩,⟨T,hT⟩⟩⟩,hbad,rfl⟩
#print axioms joint_neighborhood
end MF25.Prefix22
