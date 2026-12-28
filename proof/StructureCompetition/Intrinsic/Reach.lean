module

public import StructureCompetition.Intrinsic.Visits

/-! A simultaneous exponent retains every point of contact with each fixed semialgebraic piece. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open Set Filter Topology
open scoped unitInterval
noncomputable section

namespace Contact
open RealProjection SemiGeometry
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {ι : Type} {c : HeightRule E ι} {S : Set E} {k : ℕ}

def Reaches (c : HeightRule E ι) (k : ℕ) (S : Set E) :=
  ∀ x ∈ c.domain, x ∈ closure S → x ∈ closure (S ∩ c.testSet k x)

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma Reaches.mono {j : ℕ} (h : Reaches c k S) (le : k ≤ j) : Reaches c j S :=
  fun x hx he => closure_mono (inter_subset_inter_right S (c.test_mono k le x)) (h x hx he)

variable [Finite ι]

theorem piece_power (h : Definable c) (hs : Semi (fun x => x ∈ S)) (sub : S ⊆ c.domain) :
    ∃ k : ℕ, 0 < k ∧ Reaches c k S := by
  obtain ⟨N,hN,works⟩ := PowerEstimate.uniform_choice (visit_semi h hs)
  refine ⟨N,hN,fun x hx hcl => mem_closure_iff_nhds.mpr fun U hu => ?_⟩
  obtain ⟨δ,hδ,near⟩ := gap_small hu
  have good := works x (visit_small c hcl)
  obtain ⟨s,hs,hg⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Ioo 0 δ from
    Ioo_mem_nhdsGT hδ).and good).exists
  obtain ⟨v,hv,hgap,hb⟩ := hg (s^N) ⟨pow_pos hs.1 N,le_rfl⟩
  refine ⟨v,near v (hgap.trans hs.2),hv,sub hv,fun i hi => ?_⟩
  rcases (hb i).2 with hz|le
  · rw [sub hv i hz,zero_pow hN.ne']
    exact c.nr i v
  exact (pow_le_pow_left₀ (c.nh i v) ((hb i).1 (hx i hi)).le N).trans le

theorem family_power {α : Type} [Finite α] (h : Definable c)
    (A : α → Set E) (hs : ∀ a, Semi (fun x => x ∈ A a)) (sub : ∀ a, A a ⊆ c.domain) :
    ∃ N : ℕ, 0 < N ∧ ∀ k ≥ N, ∀ a, Reaches c k (A a) := by
  let := Fintype.ofFinite α
  choose n _ ok using fun a => piece_power h (hs a) (sub a)
  exact ⟨Finset.univ.sup n+1,Nat.succ_pos _,fun _ le a =>
    (ok a).mono ((Finset.le_sup (f := n) (Finset.mem_univ a)).trans
      ((Nat.le_succ _).trans le))⟩

end Contact

end
end StructureCompetition.Intrinsic
