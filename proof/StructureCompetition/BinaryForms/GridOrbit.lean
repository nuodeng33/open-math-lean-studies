module

public import StructureCompetition.BinaryForms.RegularContacts

/-! Transfer complete support and the exact critical value from the natural grid chart to the standard period. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d k : ℕ} {P : ℝ[X]} {b e s : ℝ} {S : Finset ℝ} {w : ℝ → ℝ}

def Exhausts (d : ℕ) (P : ℝ[X]) (b : ℝ) (S : Finset ℝ) :=
  ∀ t∈Ioc b (b+π), Active d P t ↔ t∈S

theorem Exhausts.shift (he : Exhausts d P b S) (h : Lift d P b S w) (x : ℝ) :
    Exhausts d P x (S.image (chart x)) := by
  intro t ht
  refine ⟨fun ha => ?_,fun hm => (h.shift x).sign t hm⟩
  have hv : Active d P (chart b t) := by rw [Active,trace_chart];exact ha
  exact Finset.mem_image.mpr ⟨_,(he _ (chart_mem b t)).mp hv,by rw [chart_chart,chart_self ht]⟩

theorem Exhausts.standard (he : Exhausts d P (-(π/2)) S)
    (h : Lift d P (-(π/2)) S w) :
    contacts d P=(S : Set ℝ) := by
  ext t
  constructor
  · intro ht
    exact (he t (period_chart ▸ ht.1)).mp ht.2
  intro hs
  have ht := h.loc t hs
  exact ⟨period_chart.symm ▸ ht,(he t ht).mpr hs⟩

theorem Exhausts.nonconstant (he : Exhausts d P b S) (hu : spectral d P=1) :
    Nonconstant d P := by
  obtain ⟨s,_,hs⟩ := spectral_contact d P
  obtain ⟨t,ht,hn⟩ := (Set.Ioc_infinite (show b<b+π by linarith only [pi_pos])).exists_notMem_finset S
  exact ⟨t,s,fun eq => hn ((he t ht).mp (by rw [Active,eq,hs,hu]))⟩

theorem regular_nonconstant (h : Admissible d k e) (s : ℝ) : Nonconstant d (regular d k e s) :=
  Exhausts.nonconstant (S := sites k s) (b := s-step k)
    (fun _ ht => regular_contacts h ht) (regular_spectral h s)

theorem regular_balanced (h : Admissible d k e) (s : ℝ) : Balanced d (regular d k e s) :=
  ⟨_,_,((regular_lift h s).shift (-(π/2))).support⟩

theorem regular_contact_set (h : Admissible d k e) (s : ℝ) :
    contacts d (regular d k e s) = ((sites k s).image (chart (-(π/2))) : Set ℝ) := by
  have he : Exhausts d (regular d k e s) (s-step k) (sites k s) :=
    fun _ ht => regular_contacts h ht
  exact (he.shift (regular_lift h s) (-(π/2))).standard ((regular_lift h s).shift _)

theorem regular_contact_count (h : Admissible d k e) (s : ℝ) :
    (contacts d (regular d k e s)).ncard=k := by
  rw [regular_contact_set h,Set.ncard_coe_finset,
    Finset.card_image_of_injOn (chart_inj (regular_lift h s).loc _),sites_card h.grid_pos]

theorem regular_energy (h : Admissible d k e) (s : ℝ) :
    energy d (regular d k e s)=(criticalValue d k e)⁻¹ := by
  have he := ((regular_lift h s).shift (-(π/2))).support.mass
  rw [he,Finset.sum_const,Finset.card_image_of_injOn (chart_inj (regular_lift h s).loc _),
    sites_card h.grid_pos,nsmul_eq_mul]
  have hp := h.value_pos
  have hk := h.grid_pos
  field_simp

theorem regular_ratio (h : Admissible d k e) (s : ℝ) :
    ratio d (regular d k e s)^2=criticalValue d k e := by
  rw [ratio_sq,regular_spectral h,regular_energy h,one_pow,one_div,inv_inv]

end
end StructureCompetition.BinaryForms
