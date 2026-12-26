module

public import RankCompetition.TR05.MultiApart

/-!
Each coefficient functional selects all the tangent variations in
one group. The pivot functional also sees the other groups, whose
variations have already vanished when it is applied.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset StructureCompetition.RealProjection
open scoped Classical
namespace RankCompetition.TR05.Group


namespace Growth

open Block
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}
    {I K Q : Type} {D : Type} [AddCommGroup D] [Module ℝ D]


variable {C : Chart K Q} {H : Labels I} {x z : I → K → ℝ}
    {G f : I → ℝ} {a b A B : ℝ} {J : Finset I}

theorem split_rows (hj : J ⊆ H.s)
    (h : C.Relation H x z A B G a b f)
    (he : ∀ i ∈ H.s, G i • C.der (x i) (z i) = if i ∈ J then C.der (x i) (z i) else 0) :
    a • C.val (x H.b) + b • C.der (x H.b) (x H.a) +
     (A • C.der (x H.b) (z H.b) +
       B • (C.der (x H.b) (z H.a) + C.hess (x H.b) (x H.a) (z H.b))) +
     (∑ i ∈ J, tang C (x i) (f i,z i)) +
     (∑ i ∈ H.s \ J, f i • C.val (x i)) = 0 := by
  have hs : ∑ i ∈ H.s, G i • C.der (x i) (z i) = ∑ i ∈ J, C.der (x i) (z i) := by
    rw [sum_congr rfl he,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hj]
  unfold Chart.Relation at h
  rw [hs,← sum_sdiff hj (f:=fun i => f i • C.val (x i))] at h
  simp only [tang,LinearMap.coe_mk,AddHom.coe_mk,sum_add_distrib]
  rw [← h]
  abel

theorem vanish_others (hj : J ⊆ H.s) (h : C.Relation H x z 0 0 G a b f)
    (he : ∀ i ∈ H.s, G i = if i ∈ J then 1 else 0)
    (hx : Clear C (C.two (x H.b) (x H.a)) J (H.s \ J) x) :
    ∀ i ∈ J, z i = 0 := by
  have hh := split_rows hj h (by intro i hi;rw [he i hi]; split <;> simp)
  refine (hx.use (b,a) f z ?_).2
  simpa only [Chart.two,LinearMap.coe_mk,AddHom.coe_mk,zero_smul,zero_add,add_zero,
    add_comm (b • _)] using hh

theorem vanish_velocity (hj : J ⊆ H.s) (h : C.Relation H x z 1 0 G a b f)
    (he : ∀ i ∈ H.s, G i = if i ∈ J then 1 else 0)
    (hx : Clear C (C.main (x H.b) (x H.a)) J (H.s \ J) x) :
    z H.b = -b • x H.a ∧ ∀ i ∈ J, z i = 0 := by
  have hh := split_rows hj h (by intro i hi;rw [he i hi]; split <;> simp)
  obtain ⟨hu,hv⟩ := hx.use (a,b • x H.a + z H.b,0) f z (by
    simpa only [Chart.main,LinearMap.coe_mk,AddHom.coe_mk,map_add,map_smul,
      one_smul,zero_smul,add_zero,← add_assoc] using hh)
  have ht : b • x H.a + z H.b = 0 := congrArg (fun u => u.2.1) hu
  rw [neg_smul]
  exact ⟨eq_neg_of_add_eq_zero_right ht,hv⟩

theorem vanish_pivot (hj : J ⊆ H.s) (h : C.Relation H x z 0 1 G a 0 f)
    (he : ∀ i ∈ H.s, G i • C.der (x i) (z i) = if i ∈ J then C.der (x i) (z i) else 0)
    (hx : Clear C (C.main (x H.b) (x H.a)) J (H.s \ J) x)
    {c : ℝ} (hc : z H.b = c • x H.a) :
    z H.a = 0 ∧ z H.b = 0 ∧ ∀ i ∈ J, z i = 0 := by
  have hh := split_rows hj h he
  rw [hc,Chart.hess_smul] at hh
  obtain ⟨hu,hv⟩ := hx.use (a,z H.a,c) f z (by
    simpa only [Chart.main,LinearMap.coe_mk,AddHom.coe_mk,one_smul,zero_smul,add_zero,
      zero_add,← add_assoc] using hh)
  have ht : c = 0 := congrArg (fun u => u.2.2) hu
  exact ⟨congrArg (fun u => u.2.1) hu,by rw [hc,ht,zero_smul],hv⟩

end Growth
end RankCompetition.TR05.Group
