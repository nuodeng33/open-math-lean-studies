module

public import MeanPair.Routes
public import MeanPair.Residues
public import AHistory.Main

/-! MEAN-PAIR. The complete pair closure and the compact-set comparison, with no bound on intermediate degrees. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon Topology Filter Set Metric
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

lemma joint_zero (x : Grid) (h : x ∈ jointA) (hx : Regular x) : cost x = 0 := by
  obtain ⟨hp,hm,hd⟩ := unitized_pair h hx
  exact (cost_zero x).mpr ((either_iff hm hd).mpr
    (hp.alternative hm.monic hd.monic hm.degree hd.degree))

theorem joint_closure (hm : Centered 16 M) (hd : Centered 12 D) :
    point M D ∈ closure jointA ↔ resR M D = 0 ∨ resB M = 0 ∧ resC M D = 0 := by
  constructor
  · intro h
    have hx := point_regular hm.toTop hd.toTop
    have hz := (cost_zero _).mp (require_on_closure joint_zero hx h (regular_continuous hx))
    obtain ⟨hr,hb,hc⟩ := point_rows hm.toTop hd.toTop
    rwa [hr,hb,hc] at hz
  rintro (h|h)
  · exact route_subset _ _ (first_attained hm hd h)
  exact route_subset _ _ (second_attained hm hd h)

theorem closure_split (hm : Centered 16 M) (hd : Centered 12 D) :
    point M D ∈ closure jointA ↔ point M D ∈ locus 12 4 ∪ locus 8 8 := by
  rw [mem_union,first_route hm hd,second_route hm hd,joint_closure hm hd]

/-- MEAN-PAIR (1). -/
theorem mean_pair_iff (hm : Centered 16 M) (hd : Centered 12 D) :
    jA M D = 0 ↔ resR M D = 0 ∨ resB M = 0 ∧ resC M D = 0 :=
  (jA_zero ..).trans (joint_closure hm hd)

/-- MEAN-PAIR (2). Centers can approach either locus, their intersection, or any
denominator collapse inside the given compact set. -/
theorem mean_pair_estimate {K : Set Grid} (hK : IsCompact K) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ M D : ℝ[X], Centered 16 M → Centered 12 D →
      point M D ∈ K → c*min |resR M D| (max |resB M| |resC M D|) ≤ jA M D ∧
        jA M D ≤ B*min |resR M D| (max |resB M| |resC M D|) := by
  obtain ⟨c,hc,lo⟩ := lower_compact hK joint_zero
  obtain ⟨B,hb,hi⟩ := upper_euclidean
  exact ⟨c,B,hc,hb,fun M D hm hd hx => ⟨lo M D hm hd hx,hi M D hm hd⟩⟩

end
end MultiplicationBudget.MeanPair
