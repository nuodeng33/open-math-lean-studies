module

public import TensorFrontiers.TR10.HighDegree.Frames

/-! Compact maximal-minor frames at a point of the ordinary border locus. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Set Filter Topology Matrix Module
open scoped Classical

namespace TensorFrontiers.TR10.HighDegree

variable {d n r : ℕ}

theorem row_of_dual (f : Space r →ₗ[ℂ] ℂ) :
    ∃ l : Space r, ∀ v, l ⬝ᵥ v = f v := by
  refine ⟨fun j => f (Pi.single j 1), fun v => ?_⟩
  have he := congrArg f (basis_expansion v)
  rw [map_sum] at he
  rw [← he]
  unfold dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

theorem reduce_length (hd : 0 < d) (A : Factors d n (r + 1))
    (h : Submodule.span ℂ (Set.range (columns A)) ≠ ⊤) :
    ∃ B : Factors d n r, cp B = cp A := by
  obtain ⟨f, hf, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨l, hl⟩ := row_of_dual f
  have hlne : l ≠ 0 := by
    intro he
    apply hf
    apply LinearMap.ext
    intro v
    rw [← hl, he, zero_dotProduct]
    rfl
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hlne
  change l j ≠ 0 at hj
  let c : Space (r + 1) := fun t => 1 - (l j)⁻¹ * l t
  have hc : c j = 0 := by simp [c, hj]
  let i₀ : Fin d := ⟨0, hd⟩
  let B : Factors d n r := fun b i x =>
    (if i = i₀ then c (j.succAbove b) else 1) * A (j.succAbove b) i x
  refine ⟨B, ?_⟩
  funext w
  have he : l ⬝ᵥ columns A w = 0 := by
    rw [hl]
    exact hker (Submodule.subset_span ⟨w, rfl⟩)
  have hs : (∑ t, c t * columns A w t) = cp A w := by
    simp only [c, sub_mul, one_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    rw [show (∑ t, l t * columns A w t) = 0 from he, mul_zero, sub_zero]
    rfl
  rw [← hs, Fin.sum_univ_succAbove _ j, hc, zero_mul, zero_add]
  simp only [cp, B, Finset.prod_mul_distrib, columns]
  simp

def normalized (A : Factors d n r) (c : Fin r → Word d n) : Table d n r :=
  fun w => (block (columns A) c)⁻¹ *ᵥ columns A w

def chart (c : Fin r → Word d n) : Set (Tensor d n) :=
  {S | ∃ A : Factors d n r, (block (columns A) c).det ≠ 0 ∧
    Normal (normalized A c) c ∧ ‖normalized A c‖ ≤ 1 ∧ cp A = S}

theorem border_chart {T : Tensor d n} (hd : 0 < d) (h : Border T (r+1)) :
    Border T r ∨ ∃ c : Fin (r+1) → Word d n, T ∈ closure (chart c) := by
  have hsub : Set.range (cp (d := d) (n := n) (r := r+1)) ⊆
      Set.range (cp (d := d) (n := n) (r := r)) ∪
        ⋃ c : Fin (r+1) → Word d n, chart c := by
    rintro _ ⟨A, rfl⟩
    by_cases he : Submodule.span ℂ (Set.range (columns A)) = ⊤
    · obtain ⟨c, hc, hn, hb⟩ := max_frame (columns A) he
      exact .inr (Set.mem_iUnion.mpr ⟨c, A, hc, hn, hb, rfl⟩)
    exact .inl (reduce_length hd A he)
  have ht := closure_mono hsub h
  rwa [closure_union, closure_iUnion_of_finite, Set.mem_union, Set.mem_iUnion] at ht

/-- Coordinate-normalized convergent sequence of the r-dimensional spans.
All limits and sums in the rank statement retain the entrywise topology. -/
structure Frame (T : Tensor d n) (r : ℕ) where
  E : Table d n r
  c : Fin r → Word d n
  l : Space r
  A : ℕ → Factors d n r
  regular : ∀ s, (block (columns (A s)) c).det ≠ 0
  basis : Normal E c
  limit : Tendsto (fun s => normalized (A s) c) atTop (𝓝 E)
  target : ∀ w, l ⬝ᵥ E w = T w

theorem frame_of_chart {T : Tensor d n} {c : Fin r → Word d n}
    (h : T ∈ closure (chart c)) : Nonempty (Frame T r) := by
  obtain ⟨S, hs, ht⟩ := mem_closure_iff_seq_limit.mp h
  change ∀ s, ∃ A : Factors d n r, (block (columns A) c).det ≠ 0 ∧
    Normal (normalized A c) c ∧ ‖normalized A c‖ ≤ 1 ∧ cp A = S s at hs
  choose A ha using hs
  have hb (s : ℕ) : normalized (A s) c ∈ Metric.closedBall (0 : Table d n r) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (ha s).2.2.1
  obtain ⟨E, _, σ, hσ, he⟩ := (isCompact_closedBall _ _).tendsto_subseq hb
  have he' : Tendsto (fun s => normalized (A (σ s)) c) atTop (𝓝 E) := he
  refine ⟨⟨E, c, fun j => T (c j), A ∘ σ, fun s => (ha (σ s)).1, ?_, he', ?_⟩⟩
  · intro j
    refine tendsto_nhds_unique (tendsto_pi_nhds.mp he' (c j)) ?_
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun s => ((ha (σ s)).2.1 j).symm)
  intro w
  have hl : Tendsto (fun s j => S (σ s) (c j)) atTop (𝓝 fun j => T (c j)) :=
    tendsto_pi_nhds.mpr fun j => (tendsto_pi_nhds.mp ht (c j)).comp hσ.tendsto_atTop
  have hmul : Continuous (fun v : Space r × Space r => v.1 ⬝ᵥ v.2) :=
    continuous_fst.dotProduct continuous_snd
  refine tendsto_nhds_unique
    ((hmul.tendsto _).comp (hl.prodMk_nhds (tendsto_pi_nhds.mp he' w))) ?_
  refine ((tendsto_pi_nhds.mp ht w).comp hσ.tendsto_atTop).congr' ?_
  refine Eventually.of_forall fun s => ?_
  change S (σ s) w = (fun j => S (σ s) (c j)) ⬝ᵥ normalized (A (σ s)) c w
  rw [← (ha (σ s)).2.2.2]
  exact (cp_from_frame _ _ (ha (σ s)).1 w).symm

namespace Frame

variable {T : Tensor d n} (F : Frame T r)

abbrev m : Family d n r := packet F.E
abbrev seq (s : ℕ) : Family d n r := packet (normalized (F.A s) F.c)
abbrev B (s : ℕ) : Sq r := block (columns (F.A s)) F.c

theorem eval (x : Config d n) : F.l ⬝ᵥ F.m x = ev T x := packet_row F.target x
theorem full : Submodule.span ℂ (Set.range F.m) = ⊤ := F.basis.total
theorem lim (x : Config d n) : Tendsto (fun s => F.seq s x) atTop (𝓝 (F.m x)) :=
  ((packet_cont_left x).tendsto _).comp F.limit
theorem seq_eq (s : ℕ) (x : Config d n) :
    F.seq s x = (F.B s)⁻¹ *ᵥ packet (columns (F.A s)) x :=
  packet_matrix _ _ _

end Frame

end TensorFrontiers.TR10.HighDegree
