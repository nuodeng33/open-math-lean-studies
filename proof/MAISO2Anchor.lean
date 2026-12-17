module

public import MAISO2Robust

@[expose] public section

/-! M3 calibration. Ideal threshold tests, including exterior cuts,
are converted to genuine rational profile distributions. The rounding
is uniform in the unknown model and independent of its policy. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

open MAIS.O2.Sparse
variable {P H : Type} [Fintype P] [Fintype H] {W : H → Type} [∀ b, Fintype (W b)]
    {A : MatrixData K P W} {N : Family K} {δ ε α h lam L d Z : ℝ}


def hardAnchors (N : Family K) (A : MatrixData K P W) (lam : ℝ) : Prop :=
  ∀ b w, ∃ (k l : P) (u v : ℝ), u ≤ -lam ∧ lam ≤ v ∧
    ∀ i, ∀ x ∈ N i, A i x b k w = u ∧ A i x b l w = v

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype H] in
theorem ideal_cut (ha : hardAnchors N A lam)
    (hα : 0 < α) (hu : α ≤ lam/2) (hl : lam ≤ 1) (b : H) (j : P) (w : W b)
    (t : ℝ) (ht : |t| ≤ 1) :
    ∃ q ∈ stdSimplex ℝ P, ∀ i, ∀ x ∈ N i, advantage A b q i x w = α*(A i x b j w-t) := by
  obtain ⟨k,l,u,v,h1,h2,h3⟩ := ha b w
  have hv : 0 < v-u := by linarith
  have h4 : α ≤ (1-α)*lam := by nlinarith
  have ht' := mul_le_mul_of_nonneg_left (abs_le.mp ht).1 hα.le
  have ht'' := mul_le_mul_of_nonneg_left (abs_le.mp ht).2 hα.le
  have ha' : 0 ≤ 1-α := by linarith
  let c := (α*t+(1-α)*v)/(v-u)
  have hc : 0 ≤ c := div_nonneg (by linarith [mul_le_mul_of_nonneg_left h2 ha']) hv.le
  have hc' : c ≤ 1-α := (div_le_iff₀ hv).mpr
    (by linarith [mul_le_mul_of_nonneg_left h1 ha'])
  let q : P → ℝ := fun z => (if z=j then α else 0) + (if z=k then c else 0) +
    (if z=l then 1-α-c else 0)
  refine ⟨q,⟨?_,?_⟩,?_⟩
  · intro z
    unfold q
    have hh := sub_nonneg.mpr hc'
    split_ifs <;> positivity
  · simp [q,Finset.sum_add_distrib]
  · intro i x hx
    obtain ⟨hk,hl⟩ := h3 i x hx
    have he : c*(v-u) = α*t+(1-α)*v := div_mul_cancel₀ _ hv.ne'
    simp [advantage,q,add_mul,Finset.sum_add_distrib,ite_mul,hk,hl]
    linarith only [he]

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype H] in
theorem prepare_cut (ha : hardAnchors N A lam) (hn : normalized N A)
    (hα : 0 < α) (hu : α ≤ lam/2) (hl : lam ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (b : H) (j : P) (w : W b) (t : ℝ) :
    ∃ q ∈ stdSimplex ℝ P, ∀ i, ∀ x ∈ N i,
      (h/8 ≤ A i x b j w - t → α*h/8 ≤ advantage A b q i x w) ∧
      (h/8 ≤ t - A i x b j w → advantage A b q i x w ≤ -(α*h/8)) := by
  obtain ⟨k,l,u,v,h1,h2,h3⟩ := ha b w
  have hv := mul_le_of_le_one_right hα.le hh'
  by_cases ht : |t| ≤ 1
  · obtain ⟨q,hq,he⟩ := ideal_cut ha hα hu hl b j w t ht
    refine ⟨q,hq,?_⟩
    intro i x hx
    rw [he i x hx]
    constructor <;> intro h0 <;> linarith only [mul_le_mul_of_nonneg_left h0 hα.le]
  · rw [abs_le,not_and_or] at ht
    rcases ht with ht|ht
    · refine ⟨_,single_mem_stdSimplex ℝ l,?_⟩
      intro i x hx
      have he := (abs_le.mp (normalized_bound hn i hx b j w)).1
      simp only [advantage,Pi.single_apply,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true,(h3 i x hx).2]
      constructor <;> intro h0 <;> linarith
    · refine ⟨_,single_mem_stdSimplex ℝ k,?_⟩
      intro i x hx
      have he := (abs_le.mp (normalized_bound hn i hx b j w)).2
      simp only [advantage,Pi.single_apply,ite_mul,one_mul,zero_mul,
        Finset.sum_ite_eq',Finset.mem_univ,if_true,(h3 i x hx).1]
      constructor <;> intro h0 <;> linarith

#print axioms ideal_cut
#print axioms prepare_cut

omit [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G] [Fintype H] in
theorem rational_cut (ha : hardAnchors N A lam) (hn : normalized N A)
    (hα : 0 < α) (hu : α ≤ lam/2) (hl : lam ≤ 1) (hh : 0 < h) (hh' : h ≤ 1)
    (b : H) (j : P) (w : W b) (t : ℝ) :
    ∃ q : tasks P, ∀ i, ∀ x ∈ N i,
      (h/8 ≤ A i x b j w - t → 3*α*h/32 ≤ advantage A b q.val i x w) ∧
      (h/8 ≤ t - A i x b j w → advantage A b q.val i x w ≤ -(3*α*h/32)) := by
  obtain ⟨p,hp,he⟩ := prepare_cut ha hn hα hu hl hh hh' b j w t
  let V : (P → ℝ) → ℝ := fun q => ∑ d, |q d - p d|
  have hc : Continuous V := continuous_finsetSum _ fun d _ => by fun_prop
  have h1 : V p < α*h/32 := by simp [V];positivity
  obtain ⟨q,hq,hr,_,hv⟩ := rational_face hp (U:={q | V q < α*h/32})
    (hc.continuousAt (gt_mem_nhds h1))
  refine ⟨⟨q,hq,hr⟩,?_⟩
  intro i x hx
  have h2 : |advantage A b q i x w - advantage A b p i x w| ≤ V q := by
    unfold advantage
    rw [← Finset.sum_sub_distrib]
    apply le_trans (Finset.abs_sum_le_sum_abs _ _)
    apply Finset.sum_le_sum
    intro d _
    rw [← sub_mul,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (normalized_bound hn i hx b d w)
  have hg := abs_le.mp (h2.trans (show V q < α*h/32 from hv).le)
  constructor
  · intro h0
    exact (show 3*α*h/32 ≤ advantage A b q i x w from by linarith only [hg.1,(he i x hx).1 h0])
  · intro h0
    exact (show advantage A b q i x w ≤ -(3*α*h/32) from by linarith only [hg.2,(he i x hx).2 h0])

#print axioms rational_cut

end
end MAIS.O2.Radius
