module

public import StructureCompetition.Physical45.ReadFamily

/-! Compactness turns simultaneous continuous readouts into a single bound for all gates. -/
@[expose] public section
namespace StructureCompetition.Physical45.Weights
open Polynomial Marks45 Set Filter Topology
open scoped Polynomial
noncomputable section

variable {D : Type} [TopologicalSpace D] {n : ℕ} {S : D → Bank n}
  {b : D → ℝ} {p q : D → ℝ[X]}

variable [CompactSpace D]

lemma Wire.uniform (h : Wire b S p) :
    ∃ B : ℝ, ∀ x, Read B (S x) (taylor (b x) (p x)) := by
  obtain ⟨w,hw,he⟩ := h
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn hw.continuousOn
  exact ⟨B,fun x => ⟨w x,hB x (mem_univ _),he x⟩⟩

lemma Stage.push (hs : Stage S) (hp : Wire b S p) (hq : Wire b S q) :
    Stage (extend S b (fun x => p x*q x)) := by
  obtain ⟨A,hA⟩ := hs
  obtain ⟨B,hB⟩ := hp.uniform
  obtain ⟨C,hC⟩ := hq.uniform
  refine ⟨max (max A B) C,fun x => ?_⟩
  rw [extend,taylor_mul]
  exact .append ((hA x).mono ((le_max_left ..).trans (le_max_left ..)))
    ((hB x).mono ((le_max_right ..).trans (le_max_left ..))) ((hC x).mono (le_max_right ..))

lemma Stage.finish {T : D → Bank 8} {f g : D → ℝ[X]} (hs : Stage T)
    (hf : Wire b T f) (hg : Wire b T g)
    (hp : Wire b (extend T b (fun x => f x*g x)) p) :
    ∃ B : ℝ, 0 < B ∧ ∀ x, Seven B (taylor (b x) (p x))
      (taylor (b x) (f x)) (taylor (b x) (g x)) := by
  obtain ⟨A,hA⟩ := hs
  obtain ⟨B,hB⟩ := hf.uniform
  obtain ⟨C,hC⟩ := hg.uniform
  obtain ⟨H,hH⟩ := hp.uniform
  let L := max 1 (max (max A B) (max C H))
  have ha : max A B ≤ L := (le_max_left ..).trans (le_max_right ..)
  have hc : max C H ≤ L := (le_max_right ..).trans (le_max_right ..)
  refine ⟨L,lt_max_of_lt_left zero_lt_one,fun x => ⟨T x,
    (hA x).mono ((le_max_left ..).trans ha),(hB x).mono ((le_max_right ..).trans ha),
    (hC x).mono ((le_max_left ..).trans hc),?_⟩⟩
  simpa only [extend,taylor_mul] using (hH x).mono ((le_max_right ..).trans hc)

end
end StructureCompetition.Physical45.Weights
