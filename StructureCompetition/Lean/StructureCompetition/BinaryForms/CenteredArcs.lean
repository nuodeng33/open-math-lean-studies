module

public import StructureCompetition.BinaryForms.ShiftedArcs

/-! After cutting at a prescribed direction, count samples in an arbitrary centered interval. -/

@[expose] public section

namespace StructureCompetition.BinaryForms
open Polynomial Filter Topology Set
open scoped Polynomial
noncomputable section

open Real

variable {d : ℕ} {P : ℝ[X]} {S : Finset ℝ} {b : ℝ} {A : Finset (ℝ × ℝ)}

def centerDist (γ t : ℝ) := |chart γ t-(γ+π/2)|

theorem center_bounds (γ t : ℝ) : centerDist γ t∈Icc 0 (π/2) := by
  obtain ⟨hl,hu⟩ := chart_mem γ t
  exact ⟨abs_nonneg _,abs_le.mpr ⟨by linarith only [hl],by linarith only [hu]⟩⟩

theorem centered_sine (γ t : ℝ) : |sin (t-γ)|=cos (centerDist γ t) := by
  have hn := cos_nonneg_of_mem_Icc (show centerDist γ t∈Icc (-(π/2)) (π/2) from
    ⟨(neg_nonpos.mpr (by positivity)).trans (center_bounds _ _).1,(center_bounds _ _).2⟩)
  obtain ⟨i,hi⟩ := chart_shift γ t
  rw [zsmul_eq_mul] at hi
  rw [←abs_of_nonneg hn,centerDist,cos_abs,←sub_sub,cos_sub_pi_div_two,
    show t-γ=chart γ t-γ+i*π by linarith only [hi],sin_add_int_mul_pi,
    abs_mul,abs_zpow,abs_neg,abs_one,one_zpow,one_mul]

theorem CriticalFrame.shifted_set (h : CriticalFrame d P b S) (hd : 0<d)
    (γ : ℝ) (ξ : ℝ × ℝ → ℝ) (ha : A⊆fullArcs d P b S) :
    (A.image (shiftedLeft γ ξ)).card=A.card ∧
    ∀ x∈A.image (shiftedLeft γ ξ), ∀ y∈A.image (shiftedLeft γ ξ),
      x<y → π≤d*(y-x) := by
  constructor
  · apply Finset.card_image_of_injOn
    intro u hu v hv he
    by_contra hne
    exact (not_le.mpr (add_lt_add_left (h.arc (ha hu)).lt _))
      ((h.shifted_next γ ξ (ha hu) (ha hv) hne he.le).trans he.ge)
  intro x hx y hy
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hy
  intro hl
  have hv' := h.shifted_next γ ξ (ha hu) (ha hv) (ne_of_apply_ne _ hl.ne) hl.le
  rw [mul_comm (d:ℝ),←div_le_iff₀ (by positivity : 0<(d:ℝ))]
  have hk := (h.arc (ha hu)).length hd
  change step d≤_
  unfold shiftedLeft
  unfold shiftedLeft at hv'
  linarith only [hk,hv']

theorem CriticalFrame.center_count (h : CriticalFrame d P b S) (hd : 0<d)
    (γ : ℝ) (ξ : ℝ × ℝ → ℝ) (ha : A⊆fullArcs d P b S)
    (hx : ∀ u∈A, ξ u∈Ioo u.1 u.2)
    (hk : 2≤A.card) (a : ℝ) (he : ∀ u∈A, centerDist γ (ξ u)≤a) :
    (A.card-2:ℝ)*π≤2*d*a := by
  classical
  let T := A.image (shiftedLeft γ ξ)
  obtain ⟨hc,hg⟩ := h.shifted_set hd γ ξ ha
  have ht : T.Nonempty := Finset.card_pos.mp (by rw [show T=_ from rfl,hc];omega)
  let U := T.erase (T.min' ht)
  have hu : U.card=A.card-1 := (Finset.card_erase_of_mem (T.min'_mem ht)).trans
    (congrArg (·-1) hc)
  have hv : U.Nonempty := Finset.card_pos.mp (by omega)
  have hs := separation_sum hv (u := d)
    (fun x hx y hy => hg _ (Finset.mem_of_mem_erase hx) _ (Finset.mem_of_mem_erase hy))
  obtain ⟨u,hu',hu''⟩ := Finset.mem_image.mp (T.min'_mem ht)
  have hh := T.min'_lt_of_mem_erase_min' ht (U.min'_mem hv)
  obtain ⟨v,hv',hv''⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (U.min'_mem hv))
  rw [←hu'',←hv''] at hh
  have hl := h.shifted_next γ ξ (ha hu') (ha hv') (ne_of_apply_ne _ hh.ne) hh.le
  rw [hv''] at hl
  unfold arcShift at hl
  have hb : γ+π/2-a≤U.min' hv := by
    linarith only [hl,(abs_le.mp (he u hu')).1,(hx _ hu').2]
  obtain ⟨w,hw,rw'⟩ := Finset.mem_image.mp (Finset.mem_of_mem_erase (U.max'_mem hv))
  have hm : U.max' hv≤γ+π/2+a := by
    rw [←rw',shiftedLeft,arcShift]
    linarith only [(abs_le.mp (he w hw)).2,(hx _ hw).1]
  rw [hu,Nat.cast_sub (by omega),Nat.cast_one] at hs
  have hr := mul_le_mul_of_nonneg_left (sub_le_sub hm hb) (Nat.cast_nonneg d : 0≤(d:ℝ))
  linarith only [hs,hr]

end
end StructureCompetition.BinaryForms
