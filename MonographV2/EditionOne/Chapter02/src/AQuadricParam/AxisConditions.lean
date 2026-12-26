module

public import AQuadricParam.Axis
public import AQuadricResultant.SampleMain

/-! The universal finite axis tests, their exact specialized meaning, and
a simultaneous sample witness for their nonvanishing. -/
@[expose] public section
namespace MultiplicationBudget.AQuadricParam
open Polynomial AResultant AResultant.Generic
open scoped Classical
noncomputable section

attribute [local simp] map_ofNat

variable {K : Type*} [Field K] [IsAlgClosed K]

theorem fixed_resultant_ne_zero_iff (f g : K[X]) {m n : ℕ}
    (hf : f.natDegree = m) (hm : 0 < m) (hg : g.natDegree ≤ n) :
    resultant f g m n ≠ 0 ↔ IsCoprime f g := by
  have hfn : f ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hf; omega
  rw [←hf,resultant_eq_prod_eval f g n hg (IsAlgClosed.splits f)]
  constructor
  · intro h
    apply AQuadricAxis.coprime_of_no_common_root
    intro l hl hgl
    have hmem : 0 ∈ f.roots.map g.eval :=
      Multiset.mem_map.mpr ⟨l,(mem_roots hfn).mpr hl,hgl⟩
    exact h (by rw [Multiset.prod_eq_zero_iff.mpr hmem,mul_zero])
  · intro hc
    apply mul_ne_zero (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hfn))
    intro hz
    obtain ⟨l,hl,hgl⟩ := Multiset.mem_map.mp (Multiset.prod_eq_zero_iff.mp hz)
    exact Pencil.coprime_eval_ne_zero hc (isRoot_of_mem_roots hl) hgl

theorem axis_conditions_of_good (p : Pencil K) (hb : p.Bounds) (hg : axisGoodProduct p ≠ 0) :
    IsCoprime p.c (AQuadricAxis.uResultant p) ∧
      IsCoprime p.c (AQuadricAxis.wResultant p) := by
  unfold axisGoodProduct at hg
  obtain ⟨hu,hw⟩ := mul_ne_zero_iff.mp hg
  exact ⟨(fixed_resultant_ne_zero_iff _ _ hb.c (by decide) (rawUR_degree p hb)).1 hu,
    (fixed_resultant_ne_zero_iff _ _ hb.c (by decide) (rawWR_degree p hb)).1 hw⟩

theorem axis_good_of_conditions (p : Pencil K) (hb : p.Bounds)
    (hu : IsCoprime p.c (AQuadricAxis.uResultant p))
    (hw : IsCoprime p.c (AQuadricAxis.wResultant p)) : axisGoodProduct p ≠ 0 := by
  unfold axisGoodProduct
  exact mul_ne_zero ((fixed_resultant_ne_zero_iff _ _ hb.c (by decide) (rawUR_degree p hb)).2 hu)
    ((fixed_resultant_ne_zero_iff _ _ hb.c (by decide) (rawWR_degree p hb)).2 hw)

variable [CharZero K]
open AQuadricResultant

theorem sample_axisGood :
    axisGoodProduct (sampleInput K).resultantPencil ≠ 0 :=
  axis_good_of_conditions _
    ((sampleInput K).pencil_bounds (by rw [SampleInput.T]; norm_num))
    (AQuadricAxis.sample_u_axis_coprime K) (AQuadricAxis.sample_w_axis_coprime K)

theorem specialize_sample_axisGood :
    specialize (sampleInput K) (axisGoodProduct universalPencil) ≠ 0 := by
  rw [map_axisGoodProduct,mapPencil_specialize]
  exact sample_axisGood

/-- All seven original nondegeneracy factors, encoded without division by a variable. -/
def rawGuard : Parameters :=
  kP*(TP*(pP*(qP*((pP*qP-2*TP)*((3*bP-sP 13)*discP)))))

omit [IsAlgClosed K] in
theorem specialize_rawGuard (d : AQuadric.Input K) :
    specialize d rawGuard =
      d.κ*(d.T*(d.p*(d.q*((d.p*d.q-2*d.T)*((3*d.b-d.S 13)*d.disc))))) := by
  simp [rawGuard]

omit [IsAlgClosed K] in
theorem general_iff_guard (d : AQuadric.Input K) : d.General ↔ specialize d rawGuard ≠ 0 := by
  rw [specialize_rawGuard]
  simp only [mul_ne_zero_iff,sub_ne_zero]
  exact ⟨fun h => ⟨h.k,h.t,h.p,h.q,h.sep,sub_ne_zero.mp h.axis,h.smooth⟩,fun h =>
    ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,sub_ne_zero.mpr h.2.2.2.2.2.1,h.2.2.2.2.2.2⟩⟩

omit [IsAlgClosed K] in
theorem specialize_sample_guard : specialize (sampleInput K) rawGuard ≠ 0 :=
  (general_iff_guard _).1 (SampleInput.sample_general K)

end
end MultiplicationBudget.AQuadricParam
