import KSFinalGapSigns

namespace KSFinal
noncomputable section
namespace Gap
open Forms


open KSFull KSFinal.Actual KSFinal.Quartic KSFinal.Budget
variable {d : ℚ} (hd : d≠0) (B : TraceFrame (system hd).Z (tr ℚ KSFull.C) 4)
local instance : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)

def plain : Actual.O :=
  ∑ i, ((tr ℚ KSFull.C).comp (LinearMap.mulLeft ℚ (B.w i))).smulRight (B.b i)

def sharedProjection : Actual.O :=
  plain hd B + d⁻¹ • (LinearMap.mulLeft ℚ ((system hd).E 0)*plain hd B*
    LinearMap.mulLeft ℚ ((system hd).E 0))

theorem plain_val (x : QMat) : plain hd B x=∑ i, tr ℚ KSFull.C (B.w i*x) • B.b i := by
  rw [plain,LinearMap.sum_apply]
  rfl

theorem shared_val (x : QMat) :
    sharedProjection hd B x=
    plain hd B x+d⁻¹ • ((system hd).E 0*plain hd B ((system hd).E 0*x)) := by
  simp only [sharedProjection,LinearMap.add_apply,LinearMap.smul_apply,mul_apply_eq_comp]
  rfl

theorem plain_keeps (x : QMat) (hx : x∈(system hd).Z) : plain hd B x=x := by
  rw [plain_val,B.left _ hx]

theorem plain_kills (i : Axis) (x : QMat) (h : (system hd).τ i x= -x) :
    plain hd B x=0 := by
  rw [plain_val]
  apply Finset.sum_eq_zero
  intro k _
  have hh := (system hd).trace_odd (tr ℚ KSFull.C) Matrix.trace_mul_comm i (B.w k*x)
    (by rw [Family.τ_mul,(Family.mem_Z _ _).mp (B.hw k) i,h,mul_neg])
  rw [hh,zero_smul]

theorem center_action (s : Finset Axis) (x : QMat) (hx : (system hd).signs s x) :
    plain hd B x=if s=∅ then x else 0 := by
  by_cases h : s=∅
  · subst s
    rw [ite_eq_left rfl]
    apply plain_keeps
    rw [Family.mem_Z]
    intro i
    simpa using hx i
  obtain ⟨i,hi⟩ := Finset.ne_empty_iff_nonempty.mp h
  rw [ite_eq_right h]
  exact plain_kills hd B i x ((hx i).trans (ite_eq_left hi))

theorem marked_action (s : Finset Axis) (x : QMat) (hx : (system hd).signs s x) :
    plain hd B ((system hd).E 0*x)=
      if s=Finset.univ.erase (0:Axis) then (system hd).E 0*x else 0 := by
  let F := system hd
  split
  · rename_i h
    subst s
    apply plain_keeps
    rw [Family.mem_Z]
    intro i
    rw [F.τ_mul,F.axis_sign,hx]
    split
    · rw [neg_mul,mul_neg,neg_neg]
    rfl
  rename_i h
  obtain ⟨i,hi⟩ := not_forall.mp (mt Finset.ext h)
  apply plain_kills hd B i
  rw [F.τ_mul,F.axis_sign,hx]
  by_cases hm : i∈s
  · have ht : i∉Finset.univ.erase (0:Axis) := fun e => hi ⟨fun _ => e,fun _ => hm⟩
    rw [ite_eq_left hm,ite_eq_right ht,mul_neg]
  have ht : i∈Finset.univ.erase (0:Axis) := Classical.byContradiction fun e =>
    hi ⟨fun a => (hm a).elim,fun a => (e a).elim⟩
  rw [ite_eq_right hm,ite_eq_left ht,neg_mul]

theorem shared_action (s : Finset Axis) (x : QMat) (hx : (system hd).signs s x) :
    sharedProjection hd B x=
      if s=∅ ∨ s=Finset.univ.erase (0:Axis) then x else 0 := by
  rw [shared_val,center_action hd B s x hx,marked_action hd B s x hx]
  by_cases h : s=∅
  · subst s
    simp [show (∅:Finset Axis)≠Finset.univ.erase (0:Axis) by decide +kernel]
  by_cases hh : s=Finset.univ.erase (0:Axis)
  · rw [ite_eq_right h,ite_eq_left hh,ite_eq_left (Or.inr hh),zero_add,
      ← mul_assoc,Family.sq,smul_mul_assoc,one_mul]
    exact inv_smul_smul₀ hd x
  simp [h,hh]

end Gap
end
end KSFinal
