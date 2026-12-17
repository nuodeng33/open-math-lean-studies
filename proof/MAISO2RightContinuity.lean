module

public import MAISO2Minimax

@[expose] public section

/-! Right continuity of the sharp minimax floor in the regret tolerance.
Here we vary the closed relation, so the proof needs neither sign-cell
classification nor continuity of a model-dependent optimal decoder. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)]

variable {Q : Type}
open MAIS.O2.Sparse
variable {P B : Type} [Fintype P] [Fintype B] {W : B → Type} [∀ b, Fintype (W b)]
variable {A : MatrixData K P W} {N : Family K} {δ ζ : ℝ}

variable [Nonempty G] [Nonempty B] [Nonempty P]

theorem floor_mono (hn : ∀ i, IsCompact (N i)) (ha : active N) (hc : smoothRows A)
    (hd : 0 ≤ δ) {e : ℝ} (he : δ ≤ e) : F N A δ ≤ F N A e := by
  obtain ⟨C,hac,hsc,hC,hD,hef⟩ := (theorem2 hn ha hc hd).1.1
  exact (theorem2 hn ha hc (hd.trans he)).1.2 ⟨C,hac,hsc,hC,hD.trans he,hef⟩

theorem right_continuous (hn : ∀ i, IsCompact (N i)) (ha : active N) (hc : smoothRows A)
    (hd : 0 ≤ δ) : ContinuousWithinAt (F N A) (Ici δ) δ := by
  apply tendsto_order.mpr
  constructor
  · intro a ha'
    filter_upwards [self_mem_nhdsWithin] with e he
    exact ha'.trans_le (floor_mono hn ha hc hd he)
  · intro t ht
    let S := varied N A
    let U := {z | score (slice S z) < t}
    have hu : IsOpen U := score_open (varied_closed hn hc) t
    have hv : (Prod.fst '' Uᶜ)ᶜ ∈ 𝓝 δ := by
      apply (isClosedMap_fst_of_compactSpace _ hu.isClosed_compl).isOpen_compl.mem_nhds
      rintro ⟨⟨d,π⟩,hp,rfl⟩
      have h := (floor_max (closed_experiment hn hc d) (possible ha A hd)).2.1 π
      rw [floorValue,values_eq] at h
      exact hp (h.trans_lt ht)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds hv] with e he hgood
    have hde := hd.trans (show δ ≤ e from he)
    obtain ⟨C,hC,hsm,hs,hl,hf⟩ := (theorem2 hn ha hc hde).1.1
    obtain ⟨π,hπ⟩ := (compatible_iff A N e hsm hC).mpr ⟨hs,hl⟩
    have hp : (e,π) ∈ U := by
      by_contra hp
      exact hgood ⟨(e,π),hp,rfl⟩
    obtain ⟨μ,hμ⟩ := all_upper (slice_compact (varied_closed hn hc) (e,π))
    rw [← hf,radius_score (small_compact hsm) hC]
    exact lt_of_le_of_lt (safe_lower (small_compact hsm) hC (safe_E C μ)
      (fun i x hx => hμ i x (hπ i hx))) hp

#print axioms floor_mono
#print axioms right_continuous

end
end MAIS.O2.Radius
