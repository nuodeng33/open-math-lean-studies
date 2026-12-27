module

public import StructureCompetition.ThreeShared.Window

/-! Transport membership and dimension through a limit of orthogonal projections. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {S T : ℕ → Space E} {U V : Space E}

def Arrives (S : ℕ → Space E) (U : Space E) : Prop :=
  Tendsto (fun n => (S n).starProjection) atTop (𝓝 U.starProjection)

theorem Arrives.comp (h : Arrives S U) {φ : ℕ → ℕ} (g : Tendsto φ atTop atTop) :
    Arrives (S ∘ φ) U := Tendsto.comp h g

theorem Arrives.eval (h : Arrives S U) {x : ℕ → E} {z : E} (hx : Tendsto x atTop (𝓝 z)) :
    Tendsto (fun n => (S n).starProjection (x n)) atTop (𝓝 (U.starProjection z)) := by
  have hc : Continuous (fun p : Operator E × E => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hc.continuousAt.tendsto.comp (Tendsto.prodMk_nhds h hx)

theorem Arrives.mem (h : Arrives S U) {x : ℕ → E} {z : E} (hx : Tendsto x atTop (𝓝 z))
    (hz : ∀ᶠ n in atTop, x n ∈ S n) : z ∈ U := by
  rw [← Submodule.starProjection_eq_self_iff]
  have hc : Tendsto (fun n => (S n).starProjection (x n)) atTop (𝓝 (U.starProjection z)) :=
    h.eval hx
  exact tendsto_nhds_unique hc (hx.congr' (hz.mono fun _ hn =>
    (Submodule.starProjection_eq_self_iff.mpr hn).symm))

theorem Arrives.approx (h : Arrives S U) {z : E} (hz : z ∈ U) :
    ∃ x : ℕ → E, Tendsto x atTop (𝓝 z) ∧ ∀ n, x n ∈ S n := by
  refine ⟨fun n => (S n).starProjection z,?_,fun n => (S n).starProjection_apply_mem z⟩
  have hc : Tendsto (fun n => (S n).starProjection z) atTop (𝓝 (U.starProjection z)) :=
    h.eval tendsto_const_nhds
  rwa [Submodule.starProjection_eq_self_iff.mpr hz] at hc

theorem Arrives.inc (h : Arrives S U) (g : Arrives T V)
    (hg : ∀ n, S n ≤ T n) : U ≤ V := by
  intro z hz
  obtain ⟨x,hx,hs⟩ := h.approx hz
  exact g.mem hx (Eventually.of_forall fun n => hg n (hs n))

theorem Arrives.rank (h : Arrives S U) : ∀ᶠ n in atTop, finrank ℝ (S n) = finrank ℝ U :=
  ((Metric.tendsto_nhds.mp h) 1 zero_lt_one).mono (fun _ hn => same_rank_near hn)

end

variable {d : ℕ} {S : ℕ → Reg} {U : Reg} {T : Space (Window d)}

theorem limits_inclusion
    (h : Arrives (fun n => space d (S n)) (space d U))
    (hs : ∀ n, bounded (S n) d) (hu : bounded U d) : limits S ≤ U := by
  apply (space_order (limits_bound hs) hu).mp
  rintro _ ⟨p,⟨x,hx,g⟩,rfl⟩
  exact h.mem (packed_limit hx d) (g.mono fun n z => Submodule.mem_map.mpr ⟨_,z,rfl⟩)

theorem space_limits (h : Arrives (fun n => space d (S n)) T)
    (hs : ∀ n, bounded (S n) d) (hu : bounded U d) (ht : T ≤ space d U) :
    T ≤ space d (limits S) := by
  intro z hz
  obtain ⟨p,hp,rfl⟩ := Submodule.mem_map.mp (ht hz)
  obtain ⟨x,hx,g⟩ := h.approx hz
  choose f hf he using fun n => Submodule.mem_map.mp (g n)
  have hh : Tendsto (fun n => pack d (f n)) atTop (𝓝 (pack d p)) := by
    exact hx.congr' (Eventually.of_forall fun n => (he n).symm)
  exact Submodule.mem_map.mpr ⟨p,⟨f,unpacked_limit (fun n => hs n _ (hf n)) (hu _ hp) hh,
    Eventually.of_forall hf⟩,rfl⟩

theorem limit_rank (h : Arrives (fun n => space d (S n)) T)
    (hs : ∀ n, bounded (S n) d) (hu : bounded U d) (ht : T ≤ space d U)
    {k : ℕ} (hr : ∀ n, finrank ℝ (S n) = k) :
    k ≤ finrank ℝ (limits S) := by
  obtain ⟨n,he⟩ := h.rank.exists
  rw [space_rank (hs n),hr] at he
  rw [he,← space_rank (limits_bound hs)]
  exact Submodule.finrank_mono (space_limits h hs hu ht)

end

end StructureCompetition.ThreeShared
