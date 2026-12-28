module

public import StructureCompetition.Symmetric.Spare
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}



/-- When every label has the same output, finite menus of positive capacity
and full adaptation all incur the same worst error, on arbitrary test sets. -/
theorem identical_menu_errors {X ι : Type*} [PseudoMetricSpace X] [Nonempty ι]
    (S : ι → Set X) (L K : Set X) (h : ∀ i, S i = L) (j : ℕ) (hj : 1 ≤ j) :
    W S K j = W_inf S K := by
  have ht (T : Finset ι) (hne : T.Nonempty) : menuErr S K T hne = W_inf S K := by
    unfold menuErr menuPointErr strategyErr closedAttainable W_inf globalClosure
    simp only [h, Finset.inf'_const, Set.iUnion_const]
  unfold W
  rw [show {r : ℝ | ∃ (T : Finset ι) (hT : T.Nonempty), T.card ≤ j ∧ r = menuErr S K T hT} =
    {W_inf S K} from ?_, csInf_singleton]
  ext r
  constructor
  · rintro ⟨T,hT,_,rfl⟩; exact ht T hT
  · intro hr
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨{i},Finset.singleton_nonempty _,by simpa using hj,
      (show r = W_inf S K from hr).trans (ht _ _).symm⟩

theorem one_all_menus (N : RealNorm (HermMat 𝕜 n)) (j : ℕ) (hj : 1 ≤ j) :
    WithNorm.W_norm N (outputs 𝕜 n 1) j = WithNorm.W_inf_norm N (outputs 𝕜 n 1) ∧
    WithNorm.W_inf_norm N (outputs 𝕜 n 1) =
      WithNorm.W_inf_norm N (fun _ : Unit => rankLocus 𝕜 n 1) := by
  let inst := (one_component (𝕜 := 𝕜) (n := n)).1
  have he (c) : outputs 𝕜 n 1 c = rankLocus 𝕜 n 1 := by
    rw [outputs, one_component_output, (isClosed_rankLocus 1).closure_eq]
  constructor
  · exact identical_menu_errors _ (WithNorm.ofX N '' rankLocus 𝕜 n 1) _
      (fun c => congrArg (fun L => WithNorm.ofX N '' L) (he c)) j hj
  · unfold WithNorm.W_inf_norm W_inf globalClosure
    simp only [he, Set.iUnion_const]

theorem one_opNorm (𝕜 : Type*) [RCLike 𝕜] (hn : 1 < n) (j : ℕ) (hj : 1 ≤ j) :
    WithNorm.W_inf_norm (opNormHerm 𝕜 n) (outputs 𝕜 n 1) = 1 ∧
    WithNorm.W_norm (opNormHerm 𝕜 n) (outputs 𝕜 n 1) j = 1 := by
  obtain ⟨h,hi⟩ := one_all_menus (opNormHerm 𝕜 n) j hj
  rw [h,hi,and_self]
  have ha := (opNorm_m_lt_n (𝕜 := 𝕜) hn).1
  unfold WithNorm.W_inf_norm W_inf at ha ⊢
  rw [globalClosure_sigFamily_norm] at ha
  unfold globalClosure
  simpa only [Set.iUnion_const, (isClosed_image_ofX_herm _ (isClosed_rankLocus 1)).closure_eq] using ha

theorem one_schatten (𝕜 : Type*) [RCLike 𝕜] (hn : 1 ≤ n) (t : ℝ) (ht : 1 ≤ t)
    (j : ℕ) (hj : 1 ≤ j) :
    WithNorm.W_inf_norm (schattenNorm 𝕜 n t ht) (outputs 𝕜 n 1) ^ t = 1 - 1 / (n : ℝ) ∧
    WithNorm.W_norm (schattenNorm 𝕜 n t ht) (outputs 𝕜 n 1) j ^ t = 1 - 1 / (n : ℝ) := by
  obtain ⟨h,hi⟩ := one_all_menus (schattenNorm 𝕜 n t ht) j hj
  rw [h, hi, and_self]
  exact (schatten_m_eq_one_rpow t ht hn).1

theorem spare_all_menus (hn : 2 ≤ n) (hm : n < m) (N : RealNorm (HermMat 𝕜 n))
    (j : ℕ) (hj : 1 ≤ j) :
    WithNorm.W_norm N (outputs 𝕜 n m) j = 0 := by
  let inst := (spare_component (𝕜 := 𝕜) hn hm).1
  have h : WithNorm.W_norm N (outputs 𝕜 n m) j = WithNorm.W_inf_norm N (outputs 𝕜 n m) :=
    identical_menu_errors _ (WithNorm.ofX N '' Set.univ) _
      (fun c => congrArg (fun L => WithNorm.ofX N '' L) (spare_output hn hm c)) j hj
  exact h.trans (spare_errors hn hm N).1

/-- The product of effective cones contracts to the all-zero input by
simultaneously shrinking every slot, including for an empty product. -/
theorem effective_contractible (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ) :
    ContractibleSpace (Fin m → RankOneAtom 𝕜 n) := by
  rw [contractible_iff_id_nullhomotopic]
  refine ⟨fun _ => 0, ⟨{
    toFun := fun p i => smulAtom (1 - (p.1 : ℝ)) (p.2 i)
    continuous_toFun := continuous_pi fun i => continuous_smulAtom.comp
      ((continuous_const.sub (continuous_subtypeVal.comp continuous_fst)).prodMk
        ((continuous_apply i).comp continuous_snd))
    map_zero_left := ?_
    map_one_left := ?_
  }⟩⟩
  · intro x; funext i; apply Subtype.ext; simp [smulAtom]
  · intro x; funext i; apply Subtype.ext; simp [smulAtom]

/-- On the ambient space the only cost attained as the minimum throughout
some nonempty open set is n. -/
theorem unique_typical_cost (𝕜 : Type*) [RCLike 𝕜] (hn : 2 ≤ n) (k : ℕ) :
    (interior {Y : HermMat 𝕜 n |
      IsLeast {b : ℕ | Y ∈ Set.range (effMap 𝕜 n b)} k}).Nonempty ↔ k = n := by
  have hs : Function.Surjective (effMap 𝕜 n n) := Set.range_eq_univ.mp
    ((range_effMap_eq_rankLocus n).trans (rankLocus_univ le_rfl))
  have hd := hs.denseRange.dense_image (continuous_effMap n) (square_dense hn)
  constructor
  · intro h
    obtain ⟨Y,⟨A,ha,rfl⟩,hy⟩ := hd.exists_mem_open isOpen_interior h
    exact (IsLeast.unique (interior_subset hy) (least_budget _)).trans
      (robust_full_rank hn le_rfl ha)
  · intro he; subst k
    obtain ⟨A,ha⟩ := (square_dense (𝕜 := 𝕜) hn).nonempty
    have ho : IsOpen (effMap 𝕜 n n '' robustLocus (effMap 𝕜 n n)) := by
      rw [isOpen_iff_mem_nhds]
      rintro _ ⟨B,hB,rfl⟩
      have h := robustLocus_subset_openLocus _ hB _ ((isOpen_robustLocus _).mem_nhds hB)
      rwa [closure_range_effMap, rankLocus_univ le_rfl, nhdsWithin_univ] at h
    refine ⟨_, interior_maximal ?_ ho (Set.mem_image_of_mem _ ha)⟩
    rintro _ ⟨B,hB,rfl⟩
    have h := least_budget (effMap 𝕜 n n B)
    rw [robust_full_rank hn le_rfl hB] at h
    exact h

/-- An ambient open neighborhood around a private point excludes every
other signature, so the relative open neighborhood is private as well. -/
theorem private_neighborhood (𝕜 : Type*) [RCLike 𝕜] (hm : m ≤ n) (p : Fin (m+1)) :
    ∃ U : Set (HermMat 𝕜 n), IsOpen U ∧ (U ∩ rankLocus 𝕜 n m).Nonempty ∧
      ∀ Y ∈ U ∩ rankLocus 𝕜 n m, ∀ q, Y ∈ sigFamily 𝕜 n m q ↔ q = p := by
  let S := {q : Fin (m+1) | q ≠ p}
  let U := (⋃ q ∈ S, sigFamily 𝕜 n m q)ᶜ
  obtain ⟨Y,hY,hp⟩ := private_signature (𝕜 := 𝕜) p hm
  have ho : IsOpen U := ((Set.toFinite S).isClosed_biUnion
    (f := sigFamily 𝕜 n m) fun q _ => isClosed_sigLocus m q.val).isOpen_compl
  refine ⟨U,ho,⟨Y,?_,hY⟩,?_⟩
  · intro h
    obtain ⟨q,hq,h'⟩ := Set.mem_iUnion₂.mp h
    exact hq ((hp q).mp h')
  · rintro Z ⟨hu,hz⟩ q
    have he (r) (hr : Z ∈ sigFamily 𝕜 n m r) : r = p := by
      by_contra hne
      exact hu (Set.mem_iUnion₂.mpr ⟨r,hne,hr⟩)
    rw [← iUnion_sigFamily_eq_rankLocus] at hz
    obtain ⟨r,hr⟩ := Set.mem_iUnion.mp hz
    exact ⟨he q, fun h => (show q = r from h.trans (he r hr).symm).symm ▸ hr⟩

end StructureCompetition.RankOneAtom
