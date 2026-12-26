module

public import SignCompetition.Lift
public import SignCompetition.FullDegree

/-! The two leading signs give different closed images but the sign
target is invariant under reflection. The same reflection works
at every gap. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Set Polynomial SignBudget Filter Topology StructureCompetition
namespace SignCompetition.Four

variable {b : ℝ} {s : Bool}

/-- The closed image of a patch includes all full-degree outputs on its side. -/
theorem patch_covers (b : ℝ) {p : Poly} (hp : Feasible 4 p) (hl : p.coeff 16 ∈ side s) :
    view b p ∈ closure (output 4 b '' patch s) := by
  obtain ⟨a, h, r, α, e, F, G, he⟩ := full_model hp (side_ne hl)
  have haux (e F G : ℝ) (hne : 0 ≤ e)
      (hf : ∀ x, p.eval x = p.coeff 16 * model h r α e F G (x+a)) :
      view b p ∈ closure (output 4 b '' patch s) := by
    let t : Frame := (p.coeff 16, (a, h, r), e, α, F, G)
    have ht : t ∈ closure (region s) := by
      rw [region, closure_prod_eq, closure_prod_eq, closure_prod_eq, closure_Ioi]
      exact ⟨subset_closure hl, subset_closure (mem_univ _), hne, chamber_dense _⟩
    have hp' : p = program 4 (frame t) := by
      apply Polynomial.funext
      intro x
      exact (hf x).trans (seed_eval _ _ _ _ _ _ _ _ _).symm
    rw [hp']
    exact mem_closure_image (continuous_output 4 b).continuousAt
      (mem_closure_image continuous_frame.continuousAt ht)
  rcases le_total 0 e with hpos | hneg
  · exact haux _ _ _ hpos he
  · apply haux (-e) (-F) (-G) (neg_nonneg.mpr hneg)
    intro x
    rw [he]
    simp [model]

/-- All stable outputs together are dense, with no density assumption. -/
theorem stable_dense (hb : b < 1) :
    closure (output 4 b '' stableCore (output 4 b)) = closure (range (output 4 b)) := by
  apply le_antisymm (closure_mono (image_subset_range _ _))
  apply closure_minimal _ isClosed_closure
  rintro _ ⟨z, rfl⟩
  refine closure_minimal ?_ isClosed_closure
    (mem_closure_image (continuous_output 4 b).continuousAt (full_dense z))
  rintro _ ⟨w, hw, rfl⟩
  have hl : ∃ s : Bool, (program 4 w).coeff 16 ∈ side s := by
    rcases (show (program 4 w).coeff 16 ≠ 0 from hw).lt_or_gt with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨s, hs⟩ := hl
  exact closure_mono (image_mono (patch_stable hb s)) (patch_covers b (program_feasible 4 w) hs)

def mirror (u : Trace b) : Trace b :=
  ⟨fun x => (-(u x).2, -(u x).1), u.continuous.snd.neg.prodMk u.continuous.fst.neg⟩

theorem continuous_mirror : Continuous (mirror (b := b)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h : Continuous (fun p : Trace b × Icc b 1 => p.1 p.2) :=
    continuous_fst.eval continuous_snd
  exact h.snd.neg.prodMk h.fst.neg

def Covers (b : ℝ) (S : Set (Trace b)) : Prop :=
  ∀ u ∈ closure (range (output 4 b)), u ∈ closure S ∨ mirror u ∈ closure S

theorem Covers.mono {S T : Set (Trace b)} (h : Covers b S) (hst : S ⊆ T) :
    Covers b T :=
  fun u hu => (h u hu).imp (fun h₁ => closure_mono hst h₁) (fun h₂ => closure_mono hst h₂)

theorem patch_reflection (b : ℝ) (s : Bool) : Covers b (output 4 b '' patch s) := by
  let B := closure (output 4 b '' patch s)
  let C := B ∪ mirror ⁻¹' B
  have hc : IsClosed C :=
    isClosed_closure.union (isClosed_closure.preimage continuous_mirror)
  change closure (range (output 4 b)) ⊆ C
  apply closure_minimal _ hc
  rintro _ ⟨z, rfl⟩
  refine closure_minimal ?_ hc
    (mem_closure_image (continuous_output 4 b).continuousAt (full_dense z))
  rintro _ ⟨w, hw, rfl⟩
  let p := program 4 w
  have hp := program_feasible 4 w
  change p.coeff 16 ≠ 0 at hw
  by_cases hl : p.coeff 16 ∈ side s
  · exact Or.inl (patch_covers b hp hl)
  obtain ⟨q, hq, htop, hf⟩ := reflect hp
  have hq' : q.coeff 16 ∈ side s := by
    rw [htop]
    cases s <;> simp [side] at hl ⊢ <;> first | exact lt_of_le_of_ne hl hw | exact lt_of_le_of_ne hl hw.symm
  have hv : mirror (view b p) = view b q := by
    apply ContinuousMap.ext
    intro x
    refine Prod.ext (hf _).symm ?_
    change -p.eval x.val = q.eval (-x.val)
    rw [hf, neg_neg]
  right
  change mirror (view b p) ∈ B
  rw [hv]
  exact patch_covers b hq hq'

end SignCompetition.Four
