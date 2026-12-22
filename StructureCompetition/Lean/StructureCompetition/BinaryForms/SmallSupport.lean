module

public import StructureCompetition.BinaryForms.TwoAxes

/-! One or two supported lines account for every contact and every admissible sign is realized. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {w : ℝ → ℝ} {s t a b : ℝ}

theorem axis_spectral (d : ℕ) (s : ℝ) : spectral d (axis d s)=1 := by
  have hv := trace_le d (axis d s) s
  rw [axis_value,sub_self,cos_zero,one_pow,abs_one] at hv
  refine le_antisymm ((spectral_le_iff _ _ _).mpr (fun x => ?_)) hv
  rw [axis_value,abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (abs_cos_le_one _)

theorem axis_support (d : ℕ) (hs : s∈period) (ha : |a|=1) :
    Support d (a • axis d s) {s} (fun _ => 1) := by
  refine ⟨by rw [spectral_scale,ha,axis_spectral,one_mul],?_,fun _ _ => zero_lt_one,?_⟩
  · intro t ht
    rw [Finset.mem_singleton] at ht
    subst t
    exact ⟨hs,by rwa [Active,trace_scale,axis_value,sub_self,cos_zero,one_pow,mul_one]⟩
  simp [mixture,trace_scale,axis_value]

theorem axes_support (hd : 2≤d) (hs : s∈period) (ht : t∈period) (ho : cos (s-t)=0)
    (ha : |a|=1) (hb : |b|=1) : Support d (twoAxes d s t a b) {s,t} (fun _ => 1) := by
  have hn : s≠t := by rintro rfl;simp at ho
  obtain ⟨h₁,h₂⟩ := axes_values (by omega : 0<d) ho a b
  refine ⟨le_antisymm (axes_feasible hd ho ha hb) ?_,?_,fun _ _ => zero_lt_one,?_⟩
  · exact (show |traceForm d (twoAxes d s t a b) s|=1 by rwa [h₁]).symm.trans_le
      (trace_le _ _ _)
  · intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact ⟨hs,by rwa [Active,h₁]⟩
    exact ⟨ht,by rwa [Active,h₂]⟩
  simp only [mixture,Finset.sum_pair hn,one_mul,h₁,h₂]
  rfl

theorem Support.single_all (h : Support d P {s} w) (hd : 0<d) :
    contacts d P=({s} : Set ℝ) := by
  have hs := h.active s (by simp)
  have ha : |traceForm d P s|=1 := hs.2
  ext t
  rw [Set.mem_singleton_iff]
  refine ⟨fun ht => ?_,fun he => he.symm ▸ hs⟩
  by_contra hn
  have hv : |traceForm d P t|=1 := ht.2
  rw [h.single.2,trace_scale,abs_mul,ha,one_mul,axis_value,abs_pow] at hv
  exact (pow_lt_one₀ (abs_nonneg _) (distinct_cos_lt hs.1 ht.1 (Ne.symm hn)) hd.ne').ne hv

theorem Support.double_all (h : Support d P {s,t} w) (hn : s≠t) (hd : 3≤d) :
    contacts d P=({s,t} : Set ℝ) := by
  have hs := h.active s (by simp)
  have ht := h.active t (by simp)
  obtain ⟨_,_,ho,he⟩ := h.double hn (by omega)
  ext x
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
  constructor
  · intro hx
    by_contra! hl
    have hh := axes_slack hd ho hs.2 ht.2 hs.1 ht.1 hx.1 hl.1.symm hl.2.symm
    rw [twoAxes,←he] at hh
    exact hh.ne hx.2
  rintro (rfl|rfl)
  · exact hs
  exact ht

theorem Support.small_all (h : Support d P S w) (hd : 3≤d) (hc : S.card≤2) :
    contacts d P=(S : Set ℝ) ∧ (∀ t∈S, w t=1) ∧ energy d P=S.card ∧
    ratio d P^2=1/(S.card:ℝ) := by
  have hp := Finset.card_pos.mpr h.nonempty
  have both : contacts d P=(S : Set ℝ) ∧ (∀ t∈S, w t=1) := by
    rcases (show S.card=1 ∨ S.card=2 by omega) with he|he
    · obtain ⟨t,rfl⟩ := Finset.card_eq_one.mp he
      exact ⟨by simpa using h.single_all (by omega),by simpa using h.single.1⟩
    obtain ⟨s,t,hn,rfl⟩ := Finset.card_eq_two.mp he
    obtain ⟨h₁,h₂,_⟩ := h.double hn (by omega)
    exact ⟨by simpa using h.double_all hn hd,by simp [h₁,h₂]⟩
  have he : energy d P=S.card := by
    rw [h.mass,Finset.sum_congr rfl both.2,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact ⟨both.1,both.2,he,by rw [ratio_sq,h.unit,he,one_pow]⟩

end
end StructureCompetition.BinaryForms
