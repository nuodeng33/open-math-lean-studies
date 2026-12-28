module

public import Ch4.RegularCoordinates
public import PairBSmooth.Recover

@[expose] public section

/-! Chapter 4 §4.5. Smooth recovery and a uniform estimate on compact
regular sets, measured against the full unnormalized pair program set. -/
namespace MultiplicationBudget.RegularB
open Set Metric PairB ABCCommon PairBReal PairPrefix Topology Filter
noncomputable section

abbrev EPair := MeanPair.Coeff 20 × MeanPair.Coeff 12
def encode : Ordinary ≃L[ℝ] EPair :=
  (MeanPair.asEuclidean 20).prodCongr (MeanPair.asEuclidean 12)

def actual := joint 20 12 Pair
def cost (u : Ordinary) := infDist (encode u) (encode '' actual)

def den (u : Ordinary) := (fromVec 20 u.1).coeff 20 ≠ 0 ∧ (fromVec 12 u.2).coeff 12 ≠ 0
def raw (u : Ordinary) := recover (normal 20 (fromVec 20 u.1)) (normal 12 (fromVec 12 u.2))
def good (u : Ordinary) := den u ∧ (raw u).1 4 ≠ 0
def observe (u : Ordinary) := read (raw u)
def regError (u : Ordinary) := residual (observe u)

theorem good_of_heads {G D : Polynomial ℝ} (hg : Head 20 G) (hd : Head 12 D)
    (hn : (recover G D).1 4 ≠ 0) : good (vec 20 G,vec 12 D) := by
  simp only [good,den,raw,fromVec_vec hg.degree.le,fromVec_vec hd.degree.le,
    normal_fixed hg,normal_fixed hd,hg.top,hd.top]
  exact ⟨⟨one_ne_zero,one_ne_zero⟩,hn⟩

theorem smooth_raw {u : Ordinary} (h : den u) : ContDiffAt ℝ 1 raw u :=
  PairBSmooth.smooth_recover
    (PairBSmooth.smooth_normal (PairBSmooth.smooth_read Prod.fst (by fun_prop))
      (fun _ => fromVec_cap _ _) h.1)
    (PairBSmooth.smooth_normal (PairBSmooth.smooth_read Prod.snd (by fun_prop))
      (fun _ => fromVec_cap _ _) h.2)

theorem smooth_observe {u : Ordinary} (h : good u) : ContDiffAt ℝ 1 observe u :=
  (smooth_read h.2).comp u (smooth_raw h.1)

theorem good_open : IsOpen {u | good u} := by
  have hd : IsOpen {u | den u} :=
    (isOpen_ne_fun ((cont_read 20 20).comp continuous_fst) continuous_const).inter
      (isOpen_ne_fun ((cont_read 12 12).comp continuous_snd) continuous_const)
  refine isOpen_iff_mem_nhds.mpr ?_
  intro u hu
  have hc : ContinuousAt (fun t => (raw t).1 4) u :=
    (continuous_apply 4).continuousAt.comp (smooth_raw hu.1).continuousAt.fst
  exact Filter.inter_mem (hd.mem_nhds hu.1) (hc.eventually_ne hu.2)

theorem observed_rank {u : Ordinary} (h : u ∈ actual) (hu : good u) :
    RankOne (observe u) := by
  apply (rank_iff hu.2).mp
  obtain ⟨G,D,hp,eg,ed,rfl⟩ := h
  simp only [good,den,raw,fromVec_vec eg,fromVec_vec ed] at hu
  obtain ⟨hg,hd⟩ := hu.1
  have h₁ := normal_head (by decide : 0 < 20) eg hg
  have h₂ := normal_head (by decide : 0 < 12) ed hd
  have h₃ := supportsB G D hp eg ed hg hd
  have hm := (passes_iff h₁ h₂).mp (true_passes ⟨_,_,h₁,h₂,h₃,rfl⟩)
  simpa only [raw,fromVec_vec eg,fromVec_vec ed] using hm.2

theorem actual_nonempty : actual.Nonempty :=
  ⟨_,0,0,⟨_,Grow.start.pad (by decide),Submodule.zero_mem _,Submodule.zero_mem _⟩,
    by simp,by simp,rfl⟩

theorem compact_lipschitz {K : Set Ordinary} (hK : IsCompact K) (hs : ∀ u ∈ K, good u) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ u ∈ K, ∀ v ∈ K, dist (observe u) (observe v) ≤ L*dist u v := by
  have hl : LocallyLipschitzOn K observe := by
    intro u hu
    obtain ⟨l,V,hV,h⟩ := (smooth_observe (hs _ hu)).exists_lipschitzOnWith
    exact ⟨l,V,mem_nhdsWithin_of_mem_nhds hV,h⟩
  obtain ⟨L,hL⟩ := hl.exists_lipschitzOnWith_of_compact hK
  exact ⟨L,L.coe_nonneg,fun _ hu _ hv => hL.dist_le_mul _ hu _ hv⟩

theorem regError_le_dist {K : Set Ordinary} (hK : IsCompact K) (hs : ∀ u ∈ K, good u) :
    ∃ L : ℝ, 0 < L ∧ ∀ u ∈ K, ∀ v ∈ actual, regError u ≤ L*dist u v := by
  obtain ⟨δ,hδ,hU⟩ := hK.exists_cthickening_subset_open good_open
    (show K ⊆ {z | good z} from hs)
  obtain ⟨l,_,hl⟩ := compact_lipschitz (K:=cthickening δ K) hK.cthickening hU
  have hc : ContinuousOn observe K :=
    fun u hu => (smooth_observe (hs u hu)).continuousAt.continuousWithinAt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn hc
  let A := 1+2*‖eucl.toContinuousLinearMap‖
  have hA : 0 < A := by unfold A; positivity
  let L := max 1 (max (A*l) (A*B/δ))
  have hL : 0 < L := zero_lt_one.trans_le (le_max_left ..)
  refine ⟨L,hL,?_⟩
  intro u hu v hv
  by_cases hd : dist u v ≤ δ
  · have hu' := mem_cthickening_of_dist_le u u δ K hu (by rw [dist_self];exact hδ.le)
    have hv' := mem_cthickening_of_dist_le v u δ K hu (by rw [dist_comm];exact hd)
    have h₁ : A*l ≤ L := le_trans (le_max_left ..) (le_max_right ..)
    refine (residual_le _ _ (observed_rank hv (hU hv'))).trans ?_
    refine (mul_le_mul_of_nonneg_left (hl u hu' v hv') hA.le).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ dist_nonneg
  have hr : RankOne 0 := ⟨rfl,fun i j => by simp⟩
  have h₂ : A*B/δ ≤ L := le_trans (le_max_right ..) (le_max_right ..)
  refine (residual_le _ _ hr).trans ?_
  rw [dist_zero_right]
  exact (mul_le_mul_of_nonneg_left (hB u hu) hA.le).trans
    (((div_le_iff₀ hδ).mp h₂).trans (mul_le_mul_of_nonneg_left (le_of_not_ge hd) hL.le))

theorem lower_regular {K : Set Ordinary} (hK : IsCompact K) (hs : ∀ u ∈ K, good u) :
    ∃ c : ℝ, 0 < c ∧ ∀ u ∈ K, c*regError u ≤ cost u := by
  obtain ⟨L,hL,h⟩ := regError_le_dist hK hs
  let k := ‖encode.symm.toContinuousLinearMap‖+1
  have hk : 0 < k := by unfold k; positivity
  refine ⟨(L*k)⁻¹,by positivity,?_⟩
  intro u hu
  have hj : infDist u actual ≤ k*cost u := by
    simpa [k,cost,Set.image_image] using MeanPair.transfer encode.symm
      (actual_nonempty.image encode) (encode u)
  rw [inv_mul_le_iff₀ (mul_pos hL hk),mul_assoc]
  have he : L⁻¹*regError u ≤ infDist u actual :=
    (le_infDist actual_nonempty).mpr (fun v hv => (inv_mul_le_iff₀ hL).mpr (h u hu v hv))
  exact (inv_mul_le_iff₀ hL).mp (he.trans hj)

#print axioms EPair
#print axioms encode
#print axioms actual
#print axioms cost
#print axioms den
#print axioms raw
#print axioms good
#print axioms observe
#print axioms regError
#print axioms good_of_heads
#print axioms smooth_raw
#print axioms smooth_observe
#print axioms good_open
#print axioms observed_rank
#print axioms actual_nonempty
#print axioms compact_lipschitz
#print axioms regError_le_dist
#print axioms lower_regular
end
end MultiplicationBudget.RegularB
