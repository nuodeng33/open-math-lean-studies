module

public import StructureCompetition.Symmetric.Atoms
public import StructureCompetition.Symmetric.SchattenNorm
public import StructureCompetition.Components

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- SYMMETRIC §1. At one slot the sum simply forgets the rank proof. -/
theorem effMap_one (A : Fin 1 → RankOneAtom 𝕜 n) :
    effMap 𝕜 n 1 A = (A 0).1 := by simp [effMap]

theorem robustLocus_one : robustLocus (effMap 𝕜 n 1) = Set.univ := by
  suffices h : openLocus (effMap 𝕜 n 1) = Set.univ by
    rw [robustLocus, h, interior_univ]
  apply Set.eq_univ_of_forall
  intro A U hU
  rw [closure_range_effMap, effMap_one]
  let lift : RankOneAtom 𝕜 n → Fin 1 → RankOneAtom 𝕜 n := fun x _ => x
  have hl : Continuous lift := continuous_pi fun _ => continuous_id
  have ha : lift (A 0) = A := funext fun i => congrArg A (Subsingleton.elim 0 i)
  have h : lift ⁻¹' U ∈ 𝓝 (A 0) := hl.continuousAt (by rwa [ha])
  have hv := map_nhds_subtypeVal (s := rankLocus 𝕜 n 1) (A 0)
  exact hv ▸ (show effMap 𝕜 n 1 '' U ∈ map Subtype.val (𝓝 (A 0)) from
    Filter.mem_map.mpr (mem_of_superset h fun x hx => ⟨lift x, hx, effMap_one _⟩))

theorem theorem1_one :
    IsConnected (robustLocus (effMap 𝕜 n 1)) ∧
    effMap 𝕜 n 1 '' robustLocus (effMap 𝕜 n 1) = rankLocus 𝕜 n 1 := by
  rw [robustLocus_one, Set.image_univ, range_effMap_eq_rankLocus]
  exact ⟨isConnected_effInput 1, rfl⟩

/-- Minimum exact cost, including the empty tuple. -/
theorem least_budget (Y : HermMat 𝕜 n) :
    IsLeast {k : ℕ | Y ∈ Set.range (effMap 𝕜 n k)} (Matrix.rank Y.1) := by
  simp only [range_effMap_eq_rankLocus, rankLocus, Set.mem_ofPred_eq]
  exact ⟨Nat.le_refl _, fun _ h => h⟩

/-- In an exact rank-m decomposition all sign capacities are saturated. -/
theorem saturated_inertia (A : Fin m → RankOneAtom 𝕜 n)
    (hr : Matrix.rank (effMap 𝕜 n m A).1 = m) :
    posIndex (effMap 𝕜 n m A) =
      (Finset.univ.filter fun i => 0 < atomTrace (A i)).card ∧
    negIndex (effMap 𝕜 n m A) =
      (Finset.univ.filter fun i => atomTrace (A i) < 0).card ∧
    ∀ i, A i ≠ 0 := by
  let P := Finset.univ.filter fun i => 0 < atomTrace (A i)
  let N := Finset.univ.filter fun i => atomTrace (A i) < 0
  have hd : Disjoint P N := by
    rw [Finset.disjoint_filter]; exact fun i _ hp hn => (not_lt.mpr hp.le) hn
  have hcard : P.card + N.card ≤ m := by
    rw [← Finset.card_union_of_disjoint hd]
    simpa using Finset.card_le_univ (P ∪ N)
  have hp : posIndex (effMap 𝕜 n m A) ≤ P.card := posIndex_effMap_le A
  have hn : negIndex (effMap 𝕜 n m A) ≤ N.card := negIndex_effMap_le A
  rw [← posIndex_add_negIndex_eq_rank] at hr
  change _ = P.card ∧ _ = N.card ∧ _
  refine ⟨by omega, by omega, ?_⟩
  have heq : P ∪ N = Finset.univ := Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by rw [Finset.card_union_of_disjoint hd, Finset.card_fin]; omega)
  intro i
  have hi : i ∈ P ∪ N := by rw [heq]; exact Finset.mem_univ i
  simp only [P, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact hi.elim atom_ne_zero_of_trace_pos atom_ne_zero_of_trace_neg

/-- The unique component at m = 1, including the vertex of the cone. -/
theorem one_component :
    Nonempty (ConnectedComponents (robustLocus (effMap 𝕜 n 1))) ∧
    Subsingleton (ConnectedComponents (robustLocus (effMap 𝕜 n 1))) := by
  have h := (theorem1_one (𝕜 := 𝕜) (n := n)).1
  obtain ⟨A,hA⟩ := h.nonempty
  let inst := isPreconnected_iff_preconnectedSpace.mp h.isPreconnected
  exact ⟨⟨ConnectedComponents.mk ⟨A,hA⟩⟩, inferInstance⟩

theorem one_component_output (c : ConnectedComponents (robustLocus (effMap 𝕜 n 1))) :
    effMap 𝕜 n 1 '' componentSet (effMap 𝕜 n 1) c = rankLocus 𝕜 n 1 := by
  let inst := (one_component (𝕜 := 𝕜) (n := n)).2
  have h : componentSet (effMap 𝕜 n 1) c = robustLocus (effMap 𝕜 n 1) :=
    Set.Subset.antisymm (componentSet_subset_robustLocus _ _) fun _ hx =>
      ⟨hx, Subsingleton.elim _ _⟩
  rw [h, theorem1_one.2]

/-- One representative of the actual component family. It contains both signs. -/
theorem one_component_errors (c : ConnectedComponents (robustLocus (effMap 𝕜 n 1)))
    (t : ℝ) (ht : 1 ≤ t) (hn : 1 ≤ n) :
    let F := fun _ : Unit => effMap 𝕜 n 1 '' componentSet (effMap 𝕜 n 1) c
    (WithNorm.W_inf_norm (schattenNorm 𝕜 n t ht) F) ^ t = 1 - 1 / (n : ℝ) ∧
    (WithNorm.W_norm (schattenNorm 𝕜 n t ht) F 1) ^ t = 1 - 1 / (n : ℝ) := by
  simp only [one_component_output]
  exact schatten_m_eq_one_rpow t ht hn

/-- A congruence diagonalization in descending order. -/
theorem diagonal_frame (Y : HermMat 𝕜 n) :
    ∃ P : Matrix (Fin n) (Fin n) 𝕜, IsUnit P ∧
      conjHerm P (HermMat.diag (eigDesc Y)) = Y := by
  let P : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => (eigBasis Y j).ofLp i
  have hu : P ∈ Matrix.unitaryGroup (Fin n) 𝕜 := by
    apply Matrix.mem_unitaryGroup_iff'.mpr
    ext i j
    have h := orthonormal_iff_ite.mp (eigBasis Y).orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at h
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose, P, dotProduct] using h
  refine ⟨P, ⟨⟨P, star P, hu.2, hu.1⟩, rfl⟩, ?_⟩
  conv_rhs => rw [spectral_sum Y]
  ext i j
  rw [conjHerm_coe, diag_coe, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,
    Matrix.conjTranspose_apply, coe_sum, Matrix.sum_apply, coe_smul, Matrix.smul_apply,
    rankOne_apply, P, Matrix.of_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- Exact-rank stratum with prescribed inertia. -/
def stratum (𝕜 : Type*) [RCLike 𝕜] (n m p : ℕ) : Set (HermMat 𝕜 n) :=
  {Y | posIndex Y = p ∧ negIndex Y = m - p}

lemma posIndex_eq_of_cut (Y : HermMat 𝕜 n) {p : ℕ} (hp : p ≤ n)
    (h : ∀ k : Fin n, 0 < eigDesc Y k ↔ k.val < p) : posIndex Y = p := by
  apply Nat.le_antisymm
  · exact (posIndex_le_iff Y).mpr fun k hk => not_lt.mp (fun hh => ((h k).mp hh).not_ge hk)
  · by_contra! hl
    let k : Fin n := ⟨posIndex Y, by omega⟩
    exact ((posIndex_le_iff Y).mp le_rfl k le_rfl).not_gt ((h k).mpr hl)

private def step (n m p : ℕ) (i : Fin n) : ℝ :=
  if i.val < p then 1 else if i.val < n - (m - p) then 0 else -1

private lemma step_anti (n m p : ℕ) : Antitone (step n m p) := by
  intro i j hij
  have hij' : i.val ≤ j.val := hij
  unfold step
  split_ifs <;> first | omega | norm_num

private lemma perturbed_inertia {p : ℕ} (hp : p ≤ m) (hm : m ≤ n)
    {Y : HermMat 𝕜 n} (hY : Y ∈ sigLocus 𝕜 n m p) {t : ℝ} (ht : 0 < t) :
    HermMat.diag (𝕜 := 𝕜) (fun k => eigDesc Y k + t * step n m p k) ∈ stratum 𝕜 n m p := by
  let d := fun k => eigDesc Y k + t * step n m p k
  have hd : Antitone d := fun _ _ hij => add_le_add (eigDesc_antitone Y hij)
    (mul_le_mul_of_nonneg_left (step_anti n m p hij) ht.le)
  have h1 (k : Fin n) (hk : p ≤ k.val) : eigDesc Y k ≤ 0 :=
    (posIndex_le_iff Y).mp hY.1 k hk
  have h2 (k : Fin n) (hk : k.val < n - (m - p)) : 0 ≤ eigDesc Y k := by
    have hn : posIndex (-Y) ≤ m - p := by rw [posIndex_neg]; exact hY.2
    have h := (posIndex_le_iff (-Y)).mp hn k.rev (by simp [Fin.rev]; omega)
    rw [eigDesc_neg] at h
    have he : (⟨n - 1 - k.rev.val, by omega⟩ : Fin n) = k := by
      ext; simp [Fin.rev]; omega
    rwa [he, neg_nonpos] at h
  constructor
  · apply posIndex_eq_of_cut _ (hp.trans hm)
    intro k
    rw [eigDesc_diag_of_antitone hd]
    dsimp [d, step]
    split_ifs with hk hk'
    · exact iff_of_true (by have := h2 k (by omega); linarith) hk
    · exact iff_of_false (by have := h1 k (by omega); linarith) hk
    · exact iff_of_false (by have := h1 k (by omega); linarith) hk
  · rw [← posIndex_neg]
    apply posIndex_eq_of_cut _ (by omega)
    intro j
    rw [eigDesc_neg, eigDesc_diag_of_antitone hd]
    let k : Fin n := ⟨n - 1 - j.val, by omega⟩
    change 0 < -(eigDesc Y k + t * step n m p k) ↔ j.val < m - p
    have hk : k.val = n - 1 - j.val := rfl
    unfold step
    split_ifs with hi hj
    · exact iff_of_false (by have := h2 k (by omega); linarith) (by omega)
    · exact iff_of_false (by have := h2 k hj; linarith) (by omega)
    · exact iff_of_true (by have := h1 k (by omega); linarith) (by omega)

/-- Every admissible filling of the nullspace occurs arbitrarily near Y. -/
theorem closure_stratum {p : ℕ} (hp : p ≤ m) (hm : m ≤ n) :
    closure (stratum 𝕜 n m p) = sigLocus 𝕜 n m p := by
  apply Set.Subset.antisymm
  · exact closure_minimal (fun _ h => ⟨h.1.le, h.2.le⟩) (isClosed_sigLocus m p)
  intro Y hY
  obtain ⟨P, hP, hspec⟩ := diagonal_frame Y
  let D := conjHerm P (HermMat.diag (step n m p))
  have ht : Tendsto (fun t : ℝ => Y + t • D) (𝓝[>] 0) (𝓝 Y) := by
    have h : Continuous (fun t : ℝ => Y + t • D) := continuous_const.add
      (continuous_id.smul continuous_const)
    simpa using (h.continuousWithinAt (s := Set.Ioi (0 : ℝ)) (x := 0)).tendsto
  refine mem_closure_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  let d := fun k => eigDesc Y k + t * step n m p k
  have he : Y + t • D = conjHerm P (HermMat.diag d) := by
    have hd : HermMat.diag (𝕜 := 𝕜) d = HermMat.diag (eigDesc Y) +
        t • HermMat.diag (step n m p) := by
      ext i j
      by_cases hij : i = j <;> simp [hij, d]
    rw [hd]
    conv_lhs => lhs; rw [← hspec]
    apply HermMat.ext
    simp only [D, coe_add, coe_smul, conjHerm_coe, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul]
  rw [he]
  change posIndex _ = p ∧ negIndex _ = m - p
  rw [posIndex_conjHerm_of_isUnit hP, negIndex_conjHerm_of_isUnit hP]
  exact perturbed_inertia hp hm hY ht

lemma rank_of_stratum {p : ℕ} (hp : p ≤ m) {Y : HermMat 𝕜 n}
    (hY : Y ∈ stratum 𝕜 n m p) : Matrix.rank Y.1 = m := by
  rw [← posIndex_add_negIndex_eq_rank, hY.1, hY.2, Nat.add_sub_of_le hp]

/-- Full-output-rank tuples grouped by positive-slot count. This grouping
does not presuppose a classification of the connected components. -/
def fullCount (𝕜 : Type*) [RCLike 𝕜] (n m p : ℕ) : Set (Fin m → RankOneAtom 𝕜 n) :=
  {A | Matrix.rank (effMap 𝕜 n m A).1 = m ∧
    (Finset.univ.filter fun i => 0 < atomTrace (A i)).card = p}

theorem fullCount_image {p : ℕ} (hp : p ≤ m) :
    effMap 𝕜 n m '' fullCount 𝕜 n m p = stratum 𝕜 n m p := by
  ext Y
  constructor
  · rintro ⟨A, ⟨hr, hc⟩, rfl⟩
    have he := (saturated_inertia A hr).1.trans hc
    rw [← posIndex_add_negIndex_eq_rank] at hr
    exact ⟨he, by omega⟩
  · intro h
    have hr := rank_of_stratum hp h
    have hy : Y ∈ Set.range (effMap 𝕜 n m) := by
      rw [range_effMap_eq_rankLocus]; exact hr.le
    obtain ⟨A, rfl⟩ := hy
    exact ⟨A, ⟨hr, (saturated_inertia A hr).1.symm.trans h.1⟩, rfl⟩

theorem closure_fullCount_image {p : ℕ} (hp : p ≤ m) (hm : m ≤ n) :
    closure (effMap 𝕜 n m '' fullCount 𝕜 n m p) = sigLocus 𝕜 n m p := by
  rw [fullCount_image hp, closure_stratum hp hm]

theorem private_signature (p : Fin (m + 1)) (hm : m ≤ n) :
    ∃ Y ∈ rankLocus 𝕜 n m, ∀ q : Fin (m + 1), Y ∈ sigFamily 𝕜 n m q ↔ q = p := by
  have hp : p.val ≤ m := by omega
  have hz : (0 : HermMat 𝕜 n) ∈ closure (stratum 𝕜 n m p.val) := by
    rw [closure_stratum hp hm]
    simp [sigLocus, posIndex, negIndex, eigDesc_zero]
  obtain ⟨Y, -, hY⟩ := mem_closure_iff.mp hz Set.univ isOpen_univ trivial
  refine ⟨Y,(rank_of_stratum hp hY).le, fun q => ?_⟩
  change posIndex Y ≤ q.val ∧ negIndex Y ≤ m - q.val ↔ q = p
  rw [hY.1, hY.2, Fin.ext_iff]
  omega

/-- Every neighborhood of a point of openness realizes every compatible
full-rank signature, even at lower-rank outputs. -/
theorem lift_stratum {p : ℕ} (hp : p ≤ m) (hm : m ≤ n)
    {A : Fin m → RankOneAtom 𝕜 n} (ho : A ∈ openLocus (effMap 𝕜 n m))
    (hs : effMap 𝕜 n m A ∈ sigLocus 𝕜 n m p)
    {U : Set (Fin m → RankOneAtom 𝕜 n)} (hu : U ∈ 𝓝 A) :
    ∃ B ∈ U, effMap 𝕜 n m B ∈ stratum 𝕜 n m p := by
  have h := ho U hu
  rw [closure_range_effMap, mem_nhdsWithin] at h
  obtain ⟨V, hv, ha, hsub⟩ := h
  rw [← closure_stratum hp hm] at hs
  obtain ⟨Y, hy, hs'⟩ := mem_closure_iff.mp hs V hv ha
  obtain ⟨B,hb,rfl⟩ := hsub ⟨hy,(rank_of_stratum hp hs').le⟩
  exact ⟨B,hb,hs'⟩

theorem open_inertia (hm : m ≤ n) {A : Fin m → RankOneAtom 𝕜 n}
    (ho : A ∈ openLocus (effMap 𝕜 n m)) :
    posIndex (effMap 𝕜 n m A) =
      (Finset.univ.filter fun i => 0 < atomTrace (A i)).card ∧
    negIndex (effMap 𝕜 n m A) =
      (Finset.univ.filter fun i => atomTrace (A i) < 0).card := by
  let Y := effMap 𝕜 n m A
  have hr : posIndex Y + negIndex Y ≤ m := by
    rw [posIndex_add_negIndex_eq_rank]
    have h : Y ∈ Set.range (effMap 𝕜 n m) := ⟨A,rfl⟩
    rw [range_effMap_eq_rankLocus] at h
    exact h
  constructor
  · apply le_antisymm (posIndex_effMap_le A)
    have he : ∀ᶠ B in 𝓝 A, ∀ i, 0 < atomTrace (A i) → 0 < atomTrace (B i) := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : 0 < atomTrace (A i)
      · exact ((continuous_apply i).continuousAt.eventually
          (isOpen_atomTrace_pos.eventually_mem hi)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hi h).elim
    obtain ⟨B,hb,hs⟩ := lift_stratum (p := posIndex Y) (by omega) hm ho
      (show Y ∈ sigLocus 𝕜 n m _ from ⟨by omega, by omega⟩) he
    have hr' := rank_of_stratum (show posIndex Y ≤ m by omega) hs
    refine le_trans ?_ (le_of_eq ((saturated_inertia B hr').1.symm.trans hs.1))
    exact Finset.card_le_card (Finset.monotone_filter_right Finset.univ fun i _ => hb i)
  · apply le_antisymm (negIndex_effMap_le A)
    have he : ∀ᶠ B in 𝓝 A, ∀ i, atomTrace (A i) < 0 → atomTrace (B i) < 0 := by
      refine eventually_all.mpr fun i => ?_
      by_cases hi : atomTrace (A i) < 0
      · exact ((continuous_apply i).continuousAt.eventually
          (isOpen_atomTrace_neg.eventually_mem hi)).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => (hi h).elim
    obtain ⟨B,hb,hs⟩ := lift_stratum (p := m - negIndex Y) (by omega) hm ho
      (show Y ∈ sigLocus 𝕜 n m _ from ⟨by omega, by omega⟩) he
    have hr' := rank_of_stratum (show m - negIndex Y ≤ m by omega) hs
    refine le_trans ?_ (le_of_eq ((saturated_inertia B hr').2.1.symm.trans (hs.2.trans (show m - (m - negIndex Y) = negIndex Y by omega))))
    exact Finset.card_le_card (Finset.monotone_filter_right Finset.univ fun i _ => hb i)

open scoped Classical in
/-- Pointwise openness forces exact rank on the support, including strata with zeros. -/
theorem open_rank_support (hm : m ≤ n) {A : Fin m → RankOneAtom 𝕜 n}
    (ho : A ∈ openLocus (effMap 𝕜 n m)) :
    Matrix.rank (effMap 𝕜 n m A).1 = (Finset.univ.filter fun i => A i ≠ 0).card := by
  obtain ⟨hp,hn⟩ := open_inertia hm ho
  rw [← posIndex_add_negIndex_eq_rank, hp, hn, ← Finset.card_union_of_disjoint,
    ← Finset.filter_or]
  · congr 1
    exact Finset.filter_congr fun i _ => by
      rw [or_comm, ← ne_iff_lt_or_gt, atomTrace_ne_zero_iff]
  · rw [Finset.disjoint_filter]
    exact fun i _ h k => (not_lt.mpr h.le) k

lemma sum_replace (A : Fin m → RankOneAtom 𝕜 n) (i : Fin m) (B : RankOneAtom 𝕜 n) :
    effMap 𝕜 n m (Function.update A i B) = B.1 + (effMap 𝕜 n m A - (A i).1) := by
  unfold effMap
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ (fun j => (A j).1) (Finset.mem_univ i)]
  rw [Function.update_self, add_sub_cancel_left]
  exact congrArg _ (Finset.sum_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])

lemma smulAtom_nonzero {C : RankOneAtom 𝕜 n} (hC : C ≠ 0) {t : ℝ} (ht : t ≠ 0) :
    smulAtom t C ≠ 0 := by
  intro h
  have he : t • C.val = 0 := congrArg Subtype.val h
  exact hC (Subtype.ext ((smul_eq_zero.mp he).resolve_left ht))

/-- Split one direction between two slots, keeping their sum fixed. This
rules out a zero slot even at the all-zero tuple (use opposite weights). -/
theorem robust_no_zero (h2 : 2 ≤ m) (hm : m ≤ n) {A : Fin m → RankOneAtom 𝕜 n}
    (ho : A ∈ robustLocus (effMap 𝕜 n m)) (i : Fin m) : A i ≠ 0 := by
  classical
  intro hi
  obtain ⟨j,hji⟩ : ∃ j : Fin m, j ≠ i := by
    by_cases h : i.val = 0
    · exact ⟨⟨1,by omega⟩, by intro he; have := congrArg Fin.val he; simp [h] at this⟩
    · exact ⟨⟨0,by omega⟩, by intro he; apply h; exact congrArg Fin.val he.symm⟩
  obtain ⟨C,hC,a,ha⟩ : ∃ C : RankOneAtom 𝕜 n, C ≠ 0 ∧ ∃ a : ℝ, smulAtom a C = A j := by
    by_cases hj : A j = 0
    · let v : Fin n → 𝕜 := fun _ => 1
      refine ⟨mkAtom 1 v, ?_, 0, by rw [hj]; apply Subtype.ext; simp [smulAtom]⟩
      intro he
      have hv : rankOne v = 0 := by simpa using congrArg Subtype.val he
      have hz := congrFun ((rankOne_eq_zero_iff v).mp hv) (⟨0,by omega⟩ : Fin n)
      simp [v] at hz
    · exact ⟨A j,hj,1,by apply Subtype.ext; simp [smulAtom]⟩
  let B := fun t : ℝ => Function.update (Function.update A i (smulAtom t C)) j (smulAtom (a-t) C)
  have hb : Continuous B := by
    apply continuous_pi
    intro k
    by_cases kj : k = j
    · subst k
      simp only [B, Function.update_self]
      exact continuous_smulAtom.comp ((continuous_const.sub continuous_id).prodMk continuous_const)
    by_cases ki : k = i
    · subst k
      simp only [B, Function.update_of_ne kj, Function.update_self]
      exact continuous_smulAtom.comp (continuous_id.prodMk continuous_const)
    simp only [B, Function.update_of_ne kj, Function.update_of_ne ki]
    exact continuous_const
  have h0 : B 0 = A := by
    have hz : smulAtom 0 C = A i := by rw [hi]; apply Subtype.ext; simp [smulAtom]
    simp only [B, sub_zero, ha, hz, Function.update_eq_self]
  have ht : ∀ᶠ t in 𝓝[>] (0 : ℝ), B t ∈ robustLocus (effMap 𝕜 n m) :=
    hb.continuousWithinAt (s := Set.Ioi 0) ((isOpen_robustLocus _).mem_nhds (by rwa [h0]))
  have hu : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ≠ a := by
    by_cases h : a = 0
    · subst a; filter_upwards [self_mem_nhdsWithin] with x hx using ne_of_gt hx
    · exact (eventually_ne_nhds (Ne.symm h)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨ht,hu⟩,ht0⟩ := ((ht.and hu).and (show ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t from
    self_mem_nhdsWithin)).exists
  have hout : effMap 𝕜 n m (B t) = effMap 𝕜 n m A := by
    dsimp only [B]
    rw [sum_replace, sum_replace, Function.update_of_ne hji, hi, coe_zero, ← ha]
    change (a-t) • C.val + (t • C.val + (effMap 𝕜 n m A - 0) - a • C.val) = _
    rw [sub_smul a t (C.val : HermMat 𝕜 n)]
    abel
  have hlt : (Finset.univ.filter fun k => A k ≠ 0).card <
      (Finset.univ.filter fun k => B t k ≠ 0).card := by
    apply Finset.card_lt_card
    refine ⟨Finset.monotone_filter_right _ ?_, ?_⟩
    · intro k _ hk
      by_cases h : k = j
      · subst k; simp only [B, Function.update_self]; exact smulAtom_nonzero hC (sub_ne_zero.mpr hu.symm)
      have hki : k ≠ i := by rintro rfl; contradiction
      simpa only [B, Function.update_of_ne h, Function.update_of_ne hki] using hk
    · intro hs
      have hbi : B t i ≠ 0 := by
        simp only [B, Function.update_of_ne hji.symm, Function.update_self]
        exact smulAtom_nonzero hC ht0.ne'
      exact (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hbi⟩))).2 hi
  rw [← open_rank_support hm (robustLocus_subset_openLocus _ ho),
    ← open_rank_support hm (robustLocus_subset_openLocus _ ht), hout] at hlt
  exact lt_irrefl _ hlt

theorem robust_full_rank (h2 : 2 ≤ m) (hm : m ≤ n) {A : Fin m → RankOneAtom 𝕜 n}
    (ho : A ∈ robustLocus (effMap 𝕜 n m)) : Matrix.rank (effMap 𝕜 n m A).1 = m := by
  classical
  rw [open_rank_support hm (robustLocus_subset_openLocus _ ho),
    Finset.filter_true_of_mem (fun i _ => robust_no_zero h2 hm ho i), Finset.card_fin]

end StructureCompetition.RankOneAtom
