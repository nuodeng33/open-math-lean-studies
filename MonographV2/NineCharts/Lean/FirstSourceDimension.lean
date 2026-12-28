import SourceDimension
import FirstRank.Core

/-! Incidence of the first pencil, at arbitrary characteristic-zero field
points. A nonzero solution of the odd linear equations forces the fixed
source coordinates themselves to have transcendence degree at most 15. -/
namespace MultiplicationBudget.BReflection.SourceDimension
open Set QuarterRank
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 18000

open FirstRank StagesB
variable {E : Type} [Field E] [CharZero E]

theorem wide_source (z : Point E) (H : Kernel z) (hm : z.m = 1) :
    trRank (range (frame z)) ≤ 15 := by
  apply at_most (n:=15)
  intro h
  obtain ⟨x,hx,hsub⟩ := independent_in (n:=16) h
  let L := RatFunc E
  let g := algebraMap E L
  let u : L := RatFunc.X
  let w := liftPoint g z
  have hw : Kernel w := H.map g
  have hm' : w.m = 1 := (congrArg g hm).trans (map_one g)
  obtain ⟨V,hq,hp,j,hj⟩ := cut (parameters w u) _ (extended hx) (by simp)
  obtain ⟨ha,hk,hu⟩ := bounded_triple w u hw hm' V hq hp
  have hz := parameters_bounded V w u hw hm' hq hp ha hk hu
  apply hj
  cases j with
  | inl => exact hu
  | inr i =>
    obtain ⟨r,hr⟩ := hsub i
    change g (x i) ∈ V
    have e := frame_natural (SubringClass.subtype V) (integralPoint V w hz)
    rw [integral_point_eq] at e
    rw [←hr]
    change (g ∘ frame z) r ∈ V
    rw [frame_natural]
    change frame w r ∈ V
    rw [←e]
    exact (frame (integralPoint V w hz) r).property

theorem source_kernel (z : Point E) (H : Kernel z)
    (hi : 16 ≤ trRank (range (frame z))) :
    z.m = 0 ∧ z.y = 0 ∧ z.f = 0 ∧ z.h = 0 ∧ z.j = 0 ∧ z.w = 0 ∧
      z.x = 0 ∧ z.o = 0 ∧ z.rho = 0 := by
  have hm : z.m = 0 := by
    by_contra hn
    have he : trRank (range (frame z)) ≤ 15 :=
      wide_source (projective z z.m⁻¹) (H.scale _) (mul_inv_cancel₀ hn)
    exact (by decide : ¬ (16:ℕ∞) ≤ 15) (hi.trans he)
  have hy : z.y = 0 := by
    by_contra hn
    let u := projective z z.y⁻¹
    have H' : Kernel u := H.scale _
    have a : u.m = 0 := by simp [u,projective,hm]
    have b : u.y = 1 := mul_inv_cancel₀ hn
    let T := range (middleInputs u)
    have e := middle_mem (IntermediateField.adjoin ℚ T) u H' a b
      (fun i => IntermediateField.subset_adjoin _ _ (mem_range_self i))
    have l : trRank (range (frame u)) ≤ trRank T :=
      rank_control fun _ ⟨i,hi⟩ => hi ▸ e i
    exact (rank_range_dep _ (middle_dependent u H' a b)).not_ge (hi.trans l)
  have hf : z.f = 0 := by
    by_contra hn
    let u := projective z z.f⁻¹
    have H' : Kernel u := H.scale _
    have a : u.m = 0 := by simp [u,projective,hm]
    have b : u.y = 0 := by simp [u,projective,hy]
    have c : u.f = 1 := mul_inv_cancel₀ hn
    let T := range (lastInputs u)
    have e := last_mem (IntermediateField.adjoin ℚ T) u H' a b c
      (fun i => IntermediateField.subset_adjoin _ _ (mem_range_self i))
    have l : trRank (range (frame u)) ≤ trRank T :=
      rank_control fun _ ⟨i,hi⟩ => hi ▸ e i
    exact (rank_range_dep _ (last_dependent u H' a b c)).not_ge (hi.trans l)
  exact ⟨hm,hy,hf,zero_h z H hm hy hf,zero_j z H hm hy hf,zero_w z H hm hy hf,
    zero_x z H hm hy hf,zero_o z H hm hy hf,zero_rho z H hm hy hf⟩

theorem first_source_bound (z : AffineB.Labels E)
    (hz : ∀ i, G₀ z (FirstRank.oddIndex i) = 0)
    (nz : ∃ i, OddSlot i ∧ z i ≠ 0) :
    trRank (range (frame (source z))) ≤ 15 := by
  apply at_most (n:=15)
  intro hi
  obtain ⟨hc,H⟩ := physical_kernel z hz
  have h := source_kernel _ H hi
  change z 15 = 0 ∧ z 16 = 0 ∧ z 17 = 0 ∧ z 29 = 0 ∧ z 14 = 0 ∧ z 30 = 0 ∧
    z 18 = 0 ∧ z 19 = 0 ∧ z 20 = 0 at h
  obtain ⟨h15,h16,h17,h29,h14,h30,h18,h19,h20⟩ := h
  obtain ⟨i,hi',hne⟩ := nz
  apply hne
  fin_cases i <;> simp [OddSlot,hc,h15,h16,h17,h29,h14,h30,h18,h19,h20] at hi' ⊢

#print axioms wide_source
#print axioms source_kernel
#print axioms first_source_bound
end
end MultiplicationBudget.BReflection.SourceDimension
