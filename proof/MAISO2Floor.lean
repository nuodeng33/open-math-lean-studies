module

public import MAISO2Sampling
public import MAISO2FiniteTests

@[expose] public section

/-! Adaptive minimax floor for arbitrary closed compatibility relations.
The upper strategy is implementable by a predetermined finite list of
tests followed by a randomized legal center. No measurable oracle on
unknown task policies is required: each budget has finite histories. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}

variable {ζ B η : ℝ}

theorem enough_samples (hz : ζ ∈ Ico (0:ℝ) (1/2)) {d : ℝ} (hd : 0 < d)
    (he : 0 < η) :
    ∃ N : ℕ, 0 < (N:ℝ) ∧ (N:ℝ)/((N:ℝ)*(1-2*ζ)*d)^2 ≤ η := by
  have hb : 0 < 1-2*ζ := by linarith [hz.2]
  obtain ⟨N,hN⟩ := exists_nat_gt (1 / (η*((1-2*ζ)*d)^2))
  have hn : 0 < (N:ℝ) := lt_trans (by positivity) hN
  refine ⟨N,hn,?_⟩
  rw [div_le_iff₀ (by positivity : 0 < ((N:ℝ)*(1-2*ζ)*d)^2)]
  have h := (div_lt_iff₀ (by positivity : 0 < η*((1-2*ζ)*d)^2)).mp hN
  nlinarith only [mul_lt_mul_of_pos_left h hn]

omit [Fintype G] in
theorem collect (hz : ζ ∈ Ico (0:ℝ) (1/2)) (hB : 0 ≤ B)
    (s : Finset Q) (d : Q → ℝ) (hd : ∀ q ∈ s, 0 < d q) (he : 0 < η) :
    ∃ N : ℕ, ∀ P : Premise Q K,
      (∀ z : Policy Q, ∃ μ : Randomized K, ∀ π : Policy Q,
        (∀ q ∈ s, dist (z q) (π q) < d q) → ∀ i x, P π i x → E μ i x < B) →
      guarantees P ζ N (B+η) := by
  induction s using Finset.induction_on generalizing η with
  | empty =>
    refine ⟨0,?_⟩
    intro P h
    obtain ⟨μ,hμ⟩ := h (fun _ => ⟨0,le_rfl,zero_le_one⟩)
    refine ⟨_,Plan.stop 0 μ,?_⟩
    intro π i x hp
    exact (hμ π (by simp) i x hp).le.trans (le_add_of_nonneg_right he.le)
  | @insert a s hn ih =>
    obtain ⟨M,hm⟩ := ih (fun q h => hd q (Finset.mem_insert_of_mem h)) (half_pos he)
    have ha := hd a (Finset.mem_insert_self _ _)
    obtain ⟨N,hN,hcost⟩ := enough_samples hz ha (half_pos he)
    refine ⟨M+N,?_⟩
    intro P h
    have hs (u : Coin) :
        guarantees (fun π i x => P π i x ∧ dist u (π a) < d a) ζ M (B+η/2) := by
      apply hm
      intro z
      obtain ⟨μ,hμ⟩ := h (Function.update z a u)
      refine ⟨μ,?_⟩
      intro π hπ i x hx
      refine hμ π ?_ i x hx.1
      intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hq
      · simpa using hx.2
      · have hqa : q ≠ a := fun h => hn (h ▸ hq)
        simpa [Function.update_of_ne hqa] using hπ q hq
    obtain ⟨g,hg,hg'⟩ := repeat_test a P hz ha (by positivity) hs N hN
    exact ⟨g,hg,fun π i x hp => (hg' π i x hp).trans (by linarith)⟩

theorem risk_limit [Nonempty G] {S : Law Q K} (hs : ∀ i, IsClosed (S i)) (ha : viable S)
    (hz : ζ ∈ Ico (0:ℝ) (1/2)) :
    IsGreatest (values S) (floorValue S) ∧ Tendsto (R S ζ) atTop (𝓝 (floorValue S)) := by
  refine ⟨(floor_max hs ha).1, tendsto_order.2 ⟨?_,?_⟩⟩
  · intro a h
    exact Eventually.of_forall (fun n => lt_of_lt_of_le h (budget_lower hs ha hz n))
  · intro b hb
    obtain ⟨t,ht,ht'⟩ := exists_between hb
    obtain ⟨s,d,hd,hfin⟩ := finite_tests hs ha ht
    have he := half_pos (sub_pos.mpr ht')
    obtain ⟨N,hN⟩ := collect (K:=K) hz ((floor_max hs ha).2.2.trans ht.le) s d hd he
    obtain ⟨g,hg,hg'⟩ := hN (fun π i x => (π,x) ∈ S i) hfin
    filter_upwards [eventually_ge_atTop N] with n hn
    exact lt_of_le_of_lt (csInf_le (ceil_bdd ha hz n)
      (show t+(b-t)/2 ∈ ceilings S ζ n from ⟨g,hg.pad hn,hg'⟩)) (by linarith)

#print axioms collect
#print axioms risk_limit

end
end MAIS.O2.Radius
