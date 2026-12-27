module

public import StructureCompetition.ThreeShared.Trace

/-! Compactness extracts all prefix limits along one subsequence. Each prefix retains its exact dimension. -/
@[expose] public section
namespace StructureCompetition.ThreeShared
open Polynomial Submodule Module PencilSelection SharedReadout Filter Topology
open scoped Polynomial
noncomputable section

theorem diagonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : ℕ → ℕ → Space E) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ V, Arrives (S i ∘ φ) V := by
  let K := projectors (Set.univ : Set (Space E))
  have hc : IsCompact {P : ℕ → Operator E | ∀ i, P i ∈ K} :=
    isCompact_pi_infinite (fun _ => projectors_compact Set.univ)
  let a (n i : ℕ) := (S i n).starProjection
  have hh (n) : a n ∈ {P : ℕ → Operator E | ∀ i, P i ∈ K} :=
    fun i => subset_closure ⟨S i n,Set.mem_univ _,rfl⟩
  obtain ⟨P,hP,φ,hφ,h⟩ := hc.tendsto_subseq hh
  refine ⟨φ,hφ,fun i => ⟨(P i).range,?_⟩⟩
  rw [Arrives,← projector_range (hP i)]
  exact tendsto_pi_nhds.mp h i

variable {m d : ℕ} {U : Reg}

theorem full_sequence (hd : 2^m ≤ d) (hu : bounded U d)
    (hr : finrank ℝ U = m+2) (hg : space d U ∈ grass (family d m)) :
    ∃ S : ℕ → Reg, (∀ n, Program initial m (S n) ∧ finrank ℝ (S n) = m+2) ∧
      Arrives (fun n => space d (S n)) (space d U) := by
  let B := {Y ∈ family d m | finrank ℝ Y = finrank ℝ (space d U)}
  have hh : space d U ∈ grass B := by
    rw [grass_iff_same_rank] at hg ⊢
    intro ε he
    obtain ⟨S,g,r,h⟩ := hg ε he
    exact ⟨S,⟨g,r⟩,r,h⟩
  change (space d U).starProjection ∈ closure ((fun Z => Z.starProjection) '' B) at hh
  obtain ⟨f,hf,h⟩ := mem_closure_iff_seq_limit.mp hh
  have witness (n) : ∃ S, Program initial m S ∧ finrank ℝ S = m+2 ∧
      (space d S).starProjection = f n := by
    obtain ⟨Z,⟨⟨S,g,rfl⟩,r⟩,he⟩ := hf n
    rw [space_rank (bounded_mono (program_degree g) hd),space_rank hu,hr] at r
    exact ⟨S,g,r,he⟩
  choose S hs hrank eq using witness
  exact ⟨S,fun n => ⟨hs n,hrank n⟩,h.congr' (Eventually.of_forall fun n => (eq n).symm)⟩

structure MovingFlag (m : ℕ) (U : Reg) where
  layer : ℕ → ℕ → Reg
  runs : ∀ i ≤ m, ∀ n, Program initial i (layer i n)
  next : ∀ i < m, ∀ n, Program (layer i n) 1 (layer (i+1) n)
  ranks : ∀ i ≤ m, ∀ n, finrank ℝ (layer i n) = i+2
  inside : ∀ i ≤ m, limits (layer i) ≤ U
  large : ∀ i ≤ m, i+2 ≤ finrank ℝ (limits (layer i))

theorem extract_flag (hd : 2^m ≤ d) (hu : bounded U d)
    (hr : finrank ℝ U = m+2) (hg : space d U ∈ grass (family d m)) :
    Nonempty (MovingFlag m U) := by
  obtain ⟨S,hs,h⟩ := full_sequence hd hu hr hg
  let t (n) := Classical.choice (trace_exists (hs n).1)
  obtain ⟨φ,hφ,hc⟩ := diagonal (fun i n => space d ((t n).stage i))
  let L (i n : ℕ) := (t (φ n)).stage i
  have ht : Arrives (fun n => space d (S (φ n))) (space d U) := h.comp hφ.tendsto_atTop
  have hb (i) (hi : i ≤ m) (n) : bounded (L i n) d :=
    bounded_mono ((t _).stage_degree hi) ((Nat.pow_le_pow_right (by decide) hi).trans hd)
  have inc (i) (hi : i ≤ m) (n) : L i n ≤ S (φ n) := (t _).incl hi
  have hrk (i) (hi : i ≤ m) (n) : finrank ℝ (L i n) = i+2 :=
    (t (φ n)).stage_rank (hs _).2 hi
  refine ⟨⟨L,fun i hi n => (t _).prefix_program hi,fun i hi n => (t _).step i hi,
    hrk,?_,?_⟩⟩
  · intro i hi
    have him : limits (fun n => S (φ n)) ≤ U :=
      limits_inclusion ht (fun n => bounded_mono (program_degree (hs _).1) hd) hu
    exact (limits_mono (Eventually.of_forall (inc i hi))).trans him
  · intro i hi
    obtain ⟨T,hT⟩ := hc i
    have arr : Arrives (fun n => space d (L i n)) T := hT
    exact limit_rank arr (hb i hi) hu (arr.inc ht (fun n => Submodule.map_mono (inc i hi n))) (hrk i hi)

end

end StructureCompetition.ThreeShared
