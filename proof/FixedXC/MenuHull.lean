module

public import FixedXC.Attainment
public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Fixed dictionaries on a convex hull and the span obstruction for finite lists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace FixedXC

open PolygonXC.Dictionary StructureCompetition Set
open scoped Topology Pointwise

namespace Library

variable {n w j : ℕ} {K : Set (Fin n → ℝ)}

/-- The output of a fixed dictionary is convex, even at its coefficient cap. -/
theorem convex_strategy (D : Dict n w) : Convex ℝ (strategy D) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b ha hb he
  let c : Coef w := fun k =>
    ⟨a * (x k).val + b * (y k).val, (convex_Icc (𝕜 := ℝ) (0 : ℝ) 2)
      (x k).property (y k).property ha hb he⟩
  refine ⟨c,?_⟩
  ext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,readout,c,Finset.mul_sum,
    ←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- Convexification does not change the best error of a single dictionary. -/
theorem one_hull (hk : K.Finite) (hn : K.Nonempty) (w : ℕ) :
    error (convexHull ℝ K) w 1 = error K w 1 := by
  have hc := hk.isCompact
  have hh := hk.isCompact_convexHull ℝ
  have hne := hn.convexHull (𝕜 := ℝ)
  apply le_antisymm
  · obtain ⟨D,hD⟩ := attain hc w (j := 1) le_rfl
    let t := error K w 1
    let B := Metric.closedBall (0 : Fin n → ℝ) t
    have hs : K ⊆ strategy (D 0) + B := by
      intro x hx
      obtain ⟨i,a,ha⟩ := hD x hx
      rw [Subsingleton.elim i 0] at ha
      refine Set.mem_add.mpr ⟨_,mem_range_self a, x-readout (D 0) a, ?_, add_sub_cancel _ _⟩
      exact Metric.mem_closedBall.mpr (by rwa [dist_zero_right, ←dist_eq_norm])
    have hl := convexHull_min hs ((convex_strategy _).add (convex_closedBall _ _))
    apply error_le_of_covers hh hne le_rfl (D := D)
    intro x hx
    obtain ⟨_,⟨a,rfl⟩,z,hz,rfl⟩ := Set.mem_add.mp (hl hx)
    exact ⟨0,a,by rw [dist_eq_norm,add_sub_cancel_left]; simpa [B] using hz⟩
  · obtain ⟨D,hD⟩ := attain hh w (j := 1) le_rfl
    exact error_le_of_covers hc hn le_rfl (D := D) (fun x hx =>
      hD x (subset_convexHull ℝ K hx))

/-- A convex set covered by finitely many linear subspaces is inside one
of them. Moving a small distance along a segment avoids one more subspace. -/
theorem avoid {ι : Type} (V : ι → Submodule ℝ (Fin n → ℝ)) (hc : Convex ℝ K)
    (hn : K.Nonempty) (h : ∀ i, ¬ K ⊆ V i) (T : Finset ι) :
    ∃ x ∈ K, ∀ i ∈ T, x ∉ V i := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx⟩ := hn
    exact ⟨x,hx,by simp⟩
  | @insert i T _ ih =>
    obtain ⟨x,hx,hT⟩ := ih
    by_cases hi : x ∈ V i
    · obtain ⟨y,hy,hy'⟩ := Set.not_subset.mp (h i)
      let f (t : ℝ) := (1-t) • x + t • y
      have hf : Continuous f := by unfold f; fun_prop
      let U := ⋂ k ∈ T, ((V k : Set (Fin n → ℝ)))ᶜ
      have hopen : IsOpen U := isOpen_biInter_finset
        (fun k _ => (V k).isClosed_of_finiteDimensional.isOpen_compl)
      have hu : f 0 ∈ U := by
        simp only [f,sub_zero,one_smul,zero_smul,add_zero,U,mem_iInter,mem_compl_iff]
        exact hT
      have he : f ⁻¹' U ∈ 𝓝[>] (0 : ℝ) :=
        mem_nhdsWithin_of_mem_nhds (hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu))
      obtain ⟨t,ht,ht'⟩ := Filter.nonempty_of_mem
        (Filter.inter_mem (Ioo_mem_nhdsGT zero_lt_one) he)
      refine ⟨f t,hc hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel _ _),?_⟩
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact fun hm => hy' (((V k).smul_mem_iff ht.1.ne').mp
          (((V k).add_mem_iff_right ((V k).smul_mem _ hi)).mp hm))
      · exact mem_iInter₂.mp ht' k hk
    · exact ⟨x,hx,fun k hk => (Finset.mem_insert.mp hk).elim (fun e => e.symm ▸ hi) (hT k)⟩

def space (D : Dict n w) := Submodule.span ℝ (range (fun j i => (D i j).val))

theorem space_rank (D : Dict n w) : Module.finrank ℝ (space D) ≤ w := by
  have h := finrank_range_le_card (R := ℝ) (fun j i => (D i j).val)
  rw [Fintype.card_fin] at h
  exact h

theorem mem_space (D : Dict n w) (a : Coef w) : readout D a ∈ space D := by
  have h : readout D a = ∑ j, (a j).val • (fun i => (D i j).val) := by
    ext i
    simp [readout,Finset.sum_apply,mul_comm]
  rw [h]
  exact (space D).sum_mem fun j _ => (space D).smul_mem _ (Submodule.subset_span
    (show (fun i => (D i j).val) ∈ range (fun j i => (D i j).val) from mem_range_self _))

/-- A fixed finite budget cannot even achieve zero infimal error at a width
below the linear dimension of a compact convex target. -/
theorem necessary (hc : IsCompact K) (hn : K.Nonempty) (hv : Convex ℝ K)
    (hj : 1 ≤ j) (h : error K w j = 0) : Set.finrank ℝ K ≤ w := by
  obtain ⟨D,hD⟩ := attain hc w hj
  rw [h] at hD
  by_contra hbad
  have hnot (i) : ¬ K ⊆ space (D i) := fun hs =>
    hbad ((Submodule.finrank_mono (Submodule.span_le.mpr hs)).trans (space_rank (D i)))
  obtain ⟨x,hx,hx'⟩ := avoid (fun i => space (D i)) hv hn hnot Finset.univ
  obtain ⟨i,a,ha⟩ := hD x hx
  rw [dist_le_zero] at ha
  exact hx' i (Finset.mem_univ _) (ha.symm ▸ mem_space (D i) a)

end Library

end FixedXC
