module

public import StructureCompetition.BinaryForms.DiskDerivative

/-! Both antipodal points for every projective critical direction exhaust the complex critical polynomial. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ} {A : ℕ → ℂ}

theorem inject_cis (b : ℝ) : Set.InjOn cis (Ioc b (b+2*π)) := by
  intro x hx y hy he
  obtain ⟨n,hn⟩ := (cis_eq_iff _ _).mp he
  rcases lt_trichotomy n 0 with hn'|hn'|hn'
  · have hh : (n:ℝ)≤-1 := by exact_mod_cast (show n≤-1 by omega)
    linarith only [hn,hx.1,hy.2,mul_le_mul_of_nonneg_right hh pi_pos.le]
  · rw [hn',Int.cast_zero,zero_mul] at hn
    exact sub_eq_zero.mp hn
  have hh : (1:ℝ)≤n := by exact_mod_cast (show 1≤n by omega)
  linarith only [hn,hx.2,hy.1,mul_le_mul_of_nonneg_right hh pi_pos.le]

theorem CriticalFrame.doubled (h : CriticalFrame d P b S) :
    ∃ T : Finset ℂ, T.card=2*d ∧ ∀ z∈T, ‖z‖=1 ∧
      ∃ x, cis x=z ∧ traceForm d (rotor d P) x=0 := by
  classical
  let U := S.image (·+π)
  have hu (x) (hx : x∈U) : x∈Ioc (b+π) (b+2*π) := by
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hl,hr⟩ := h.location _ hy
    exact ⟨by linarith only [hl],by linarith only [hr]⟩
  have hi : (↑(S∪U) : Set ℝ)⊆Ioc b (b+2*π) := by
    intro x hx
    rcases Finset.mem_union.mp hx with hs|hs
    · obtain ⟨hl,hr⟩ := h.location _ hs
      exact ⟨hl,by linarith only [hr,pi_pos]⟩
    obtain ⟨hl,hr⟩ := hu _ hs
    exact ⟨by linarith only [hl,pi_pos],hr⟩
  have hs : Disjoint S U := Finset.disjoint_left.mpr
    (fun x hx hy => (hu _ hy).1.not_ge (h.location _ hx).2)
  refine ⟨(S∪U).image cis,?_,fun z hz => ?_⟩
  · have hv : U.card=S.card :=
      Finset.card_image_of_injective _ (fun _ _ he => add_right_cancel he)
    rw [Finset.card_image_of_injOn ((inject_cis b).mono hi),Finset.card_union_of_disjoint hs,
      hv,h.size,two_mul]
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
  refine ⟨circle_norm _,x,rfl,?_⟩
  rcases Finset.mem_union.mp hx with hs|hs
  · exact ((h.marks _).mp hs).2
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hs
  rw [antipodal,((h.marks _).mp hy).2,mul_zero]

theorem CriticalFrame.disk_regular (h : CriticalFrame d P b S) (hd : 0<d)
    (ha : FourierData d P A) {z : ℂ} (hz : ‖z‖≠1) :
    (diskCritical d (diskPolynomial d A)).eval z≠0 := by
  classical
  let H := diskCritical d (diskPolynomial d A)
  have hn : H≠0 := by
    have h₀ : (diskPolynomial d A).eval 0≠0 :=
      norm_pos_iff.mp (ha.disk_center.symm ▸ h.top_positive)
    intro he
    have hv : H.eval 0=0 := by rw [he,eval_zero]
    rw [show H=_ from rfl,diskCritical_eval,zero_mul,zero_sub,neg_eq_zero] at hv
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') h₀ hv
  obtain ⟨T,hc,ht⟩ := h.doubled
  have hs : T ⊆ H.roots.toFinset := by
    intro x hx
    obtain ⟨t,rfl,he⟩ := (ht _ hx).2
    exact Multiset.mem_toFinset.mpr ((mem_roots hn).mpr ((ha.disk_critical_zero _).mpr he))
  have hv := Multiset.toFinset_card_le H.roots
  have he : T=H.roots.toFinset := Finset.eq_of_subset_of_card_le hs (by
    rw [hc]
    exact (hv.trans (card_roots' H)).trans (diskCritical_degree hd A))
  intro hz'
  apply hz
  exact (ht z (he.symm ▸ Multiset.mem_toFinset.mpr ((mem_roots hn).mpr hz'))).1

end
end StructureCompetition.BinaryForms
