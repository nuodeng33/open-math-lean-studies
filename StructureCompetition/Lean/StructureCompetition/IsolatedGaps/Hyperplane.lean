module

public import StructureCompetition.IsolatedGaps.Negative

/-! A full neighborhood at every exact single drop, and closure on the whole lower hyperplane. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module Set Filter Topology MeasureTheory
open scoped Polynomial
noncomputable section

def negativeRegion (l : Level) : Set (VectorAt l.degree) :=
  {x | negativeTest l.degree (make x)}

lemma negative_open (l : Level) : IsOpen (negativeRegion l) := by
  apply isOpen_lt
  · exact (continuous_const.mul (coefficient_cont _)).mul (coefficient_cont _)
  exact continuous_const.mul ((coefficient_cont _).pow 2)

variable {l : Level} {x : VectorAt l.degree}

lemma sign_at_drop (ht : (make x).coeff l.degree = 0)
    (hb : (make x).coeff (l.degree-1) ≠ 0) : x ∈ negativeRegion l := by
  have hh := l.degree_pos
  have hn : (1:ℝ) < l.degree := by exact_mod_cast (show 1 < l.degree by omega)
  rw [negativeRegion,mem_ofPred_eq,negativeTest,ht,mul_zero,zero_mul]
  exact mul_pos (sub_pos.mpr hn) (sq_pos_of_ne_zero hb)

theorem region_exact (l : Level) (c : ℝ) :
    negativeRegion l ∩ {y | (make y).coeff l.degree ≠ 0} ⊆ baseSet l c := by
  rintro y ⟨hy,ht⟩
  exact (base_iff ..).mpr (negative_full (leading_degree ht) hy c)

lemma region_closure (l : Level) (c : ℝ) :
    negativeRegion l ⊆ closure (baseSet l c) := by
  intro y hy
  have ht := Measure.dense_of_ae (leading_ae l.degree)
  exact closure_mono (region_exact l c) ((negative_open l).inter_closure ⟨hy,ht y⟩)

theorem drop_neighborhood (ht : (make x).coeff l.degree = 0)
    (hb : (make x).coeff (l.degree-1) ≠ 0) (c : ℝ) :
    ∀ᶠ y in 𝓝 x, (make y).coeff l.degree ≠ 0 → y ∈ baseSet l c := by
  filter_upwards [(negative_open l).mem_nhds (sign_at_drop ht hb)] with y hy
  exact fun he => region_exact l c ⟨hy,he⟩

lemma region_nonempty (l : Level) : (negativeRegion l).Nonempty := by
  let v : VectorAt l.degree := fun i => if i.val = l.degree-1 then 1 else 0
  have hn := l.degree_pos
  refine ⟨v,sign_at_drop ?_ ?_⟩
  · have h := make_get v ⟨l.degree,by omega⟩
    simpa only [v,ite_eq_right (by omega : l.degree ≠ l.degree-1)] using h
  have h := make_get v ⟨l.degree-1,by omega⟩
  exact h.trans_ne (by simp [v])

theorem drop_closure (ht : (make x).coeff l.degree = 0) (c : ℝ) :
    x ∈ closure (baseSet l c) := by
  by_cases hb : (make x).coeff (l.degree-1) ≠ 0
  · exact region_closure l c (sign_at_drop ht hb)
  push Not at hb
  let f (t : ℝ) : VectorAt l.degree := fun i => if i.val = l.degree-1 then t else x i
  have hn := l.degree_pos
  have he : f 0 = x := by
    funext i
    dsimp only [f]
    split
    next hi => rw [← make_get x i,hi,hb]
    rfl
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i.val = l.degree-1
    · simp only [f,hi,ite_true];exact continuous_id
    simp only [f,hi,ite_false];exact continuous_const
  have hh : Tendsto f (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    simpa only [he] using (hf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  refine closure_minimal (region_closure l c) isClosed_closure (mem_closure_of_tendsto hh ?_)
  filter_upwards [self_mem_nhdsWithin] with t h
  apply sign_at_drop
  · have ha := make_get (f t) ⟨l.degree,by omega⟩
    rw [← show (make x).coeff l.degree = 0 from ht]
    exact ha.trans ((show f t ⟨l.degree,by omega⟩ = x ⟨l.degree,by omega⟩ from
      ite_eq_right (by omega : l.degree ≠ l.degree-1)).trans (make_get x _).symm)
  have ha := make_get (f t) ⟨l.degree-1,by omega⟩
  exact ha.trans_ne (by simpa only [f,ite_true] using (show t ≠ 0 from h))

end

end StructureCompetition.IsolatedGaps
