module

public import PairC.Continuity

/-! PAIR-CHARTS. Finite-position converse even when the limiting prefix has zero residue. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

variable {p : Base} {K N : Six} {x : Four} {a : Aux} {j b r s t : ℝ} {y : Data}

lemma regular_subset : regular ⊆ raw := fun _ h => h.1

lemma regular_record (p : Base) (a : Aux) (b : ℝ) (x : Four) :
    record p a b (q p x) ∈ closure regular := by
  by_cases ht : p 4 = 0
  · let P (t : ℝ) : Base := ![p 0,p 1,p 2,p 3,t,p 5,p 6,p 7]
    have he : P 0 = p := by ext i;fin_cases i <;> simp [P,ht]
    have hp : Continuous P := by
      apply continuous_pi
      intro i
      fin_cases i <;> simp [P] <;> fun_prop
    have hy : Continuous (fun t => q (P t) x) := q_continuous.comp (hp.prodMk continuous_const)
    refine via_puncture (fun t => record (P t) a b (q (P t) x))
      (ct_record hp continuous_const continuous_const hy).continuousAt (by rw [he]) ?_
    filter_upwards [at_nonzero] with t hn
    exact ⟨record_square _ _ _ _,hn⟩
  exact subset_closure ⟨record_square _ _ _ _,ht⟩

theorem raw_subset : raw ⊆ closure regular := by
  rintro y ⟨b,hb,x,hx⟩
  have eq := regular_record y.1 y.2.1 b x
  rwa [hx,record_id hb] at eq

theorem regular_dense : closure regular = closure raw :=
  Subset.antisymm (closure_mono regular_subset) (closure_minimal raw_subset isClosed_closure)

theorem record_limit (a : Aux) (b : ℝ) (h : Test p K) : record p a b K ∈ closure raw := by
  let F : SqData → Data := fun z => record z.1 a b z.2
  have hc : Continuous F :=
    ct_record continuous_fst continuous_const continuous_const continuous_snd
  have sub : F '' squareGraph ⊆ raw := by
    rintro _ ⟨⟨u,v⟩,hv,rfl⟩
    obtain ⟨x,hx⟩ := hv
    change q u x = v at hx
    subst v
    exact record_square _ _ _ _
  exact closure_mono sub (image_closure_subset_closure_image hc
    (mem_image_of_mem _ ((test_iff p K).mpr h)))

theorem finiteTrial.mem (h : finiteTrial y b) : y ∈ closure raw := by
  have hm := record_limit y.2.1 b h.2
  rwa [record_id h.1] at hm

lemma finite_cross {p : ℕ → Data} {B : ℕ → ℝ}
    (hp : Tendsto p atTop (𝓝 y)) (hb : Tendsto B atTop (𝓝 b))
    (h : ∀ i, Cross (p i) (B i) ∧
      Square (p i).1 (trial (p i).1 (p i).2.1 (p i).2.2 (B i))) :
    finiteTrial y b := by
  apply closed_trials.mem_of_tendsto (hp.prodMk_nhds hb)
  filter_upwards with i
  exact ⟨(h i).1,.inl (h i).2⟩

end
end MultiplicationBudget.PairC
