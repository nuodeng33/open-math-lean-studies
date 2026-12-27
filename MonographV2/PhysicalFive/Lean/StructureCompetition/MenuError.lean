module

public import StructureCompetition.Basic
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Menu Errors: Lipschitzness, Compact Attainment, Monotonicity, and Convergence

Formalizes the analytic foundations of §1 of `StructureCompetition/INTRINSIC.md`:
- 1-Lipschitzness of `e_h`, `menuPointErr`, and `infDist · L`.
- Attainment of maxima on nonempty compact `K`.
- Lower bound `W_∞ ≤ W_j` and monotonicity `W_{j₂} ≤ W_{j₁}`.
- Monotone convergence `W_j ↓ W_∞` as `j → ∞` even for infinite families.
- Non-attainment example (`K = [0, 1]`, `B_i = [0, 1 - 1/(i+1)]`) and
  arbitrary strategy split example (`K = {-1, 1}` on `ℝ`).
-/

@[expose] public section

namespace StructureCompetition

section BasicProperties

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}

lemma strategyErr_nonneg (S : ι → Set X) (h : ι) (x : X) : 0 ≤ strategyErr S h x :=
  Metric.infDist_nonneg

lemma menuPointErr_nonneg (S : ι → Set X) (T : Finset ι) (hT : T.Nonempty) (x : X) :
    0 ≤ menuPointErr S T hT x := by
  unfold menuPointErr
  exact Finset.le_inf' hT _ (fun h _ => strategyErr_nonneg S h x)

lemma strategyErr_eq_infDist_S (S : ι → Set X) (h : ι) (x : X) :
    strategyErr S h x = Metric.infDist x (S h) :=
  Metric.infDist_closure

lemma infDist_globalClosure_le_strategyErr (S : ι → Set X) (h : ι) (x : X)
    (hS : (S h).Nonempty) :
    Metric.infDist x (globalClosure S) ≤ strategyErr S h x := by
  unfold strategyErr globalClosure closedAttainable
  rw [Metric.infDist_closure, Metric.infDist_closure]
  exact Metric.infDist_le_infDist_of_subset (Set.subset_iUnion S h) hS

lemma infDist_globalClosure_le_menuPointErr (S : ι → Set X) (T : Finset ι) (hT : T.Nonempty)
    (x : X) (hS : ∀ h, (S h).Nonempty) :
    Metric.infDist x (globalClosure S) ≤ menuPointErr S T hT x := by
  unfold menuPointErr
  exact Finset.le_inf' hT _ (fun h _ => infDist_globalClosure_le_strategyErr S h x (hS h))

lemma lipschitzWith_strategyErr (S : ι → Set X) (h : ι) :
    LipschitzWith 1 (strategyErr S h) :=
  Metric.lipschitz_infDist_pt (closedAttainable S h)

lemma lipschitzWith_infDist_globalClosure (S : ι → Set X) :
    LipschitzWith 1 (fun x => Metric.infDist x (globalClosure S)) :=
  Metric.lipschitz_infDist_pt (globalClosure S)

lemma lipschitzWith_menuPointErr (S : ι → Set X) (T : Finset ι) (hT : T.Nonempty) :
    LipschitzWith 1 (menuPointErr S T hT) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add]
    obtain ⟨h, hh, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun h => strategyErr S h x)
    have h1 : menuPointErr S T hT y ≤ strategyErr S h y :=
      Finset.inf'_le (f := fun h => strategyErr S h y) hh
    have h2 : strategyErr S h y - strategyErr S h x ≤ dist x y := by
      have := (lipschitzWith_strategyErr S h).dist_le_mul y x
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this
      rw [dist_comm] at this
      exact (abs_le.mp this).2
    have h3 : menuPointErr S T hT x = strategyErr S h x := hmin
    linarith
  · rw [sub_le_iff_le_add]
    obtain ⟨h, hh, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun h => strategyErr S h y)
    have h1 : menuPointErr S T hT x ≤ strategyErr S h x :=
      Finset.inf'_le (f := fun h => strategyErr S h x) hh
    have h2 : strategyErr S h x - strategyErr S h y ≤ dist x y := by
      have := (lipschitzWith_strategyErr S h).dist_le_mul x y
      simp only [NNReal.coe_one, one_mul, Real.dist_eq] at this
      exact (abs_le.mp this).2
    have h3 : menuPointErr S T hT y = strategyErr S h y := hmin
    linarith

lemma continuous_strategyErr (S : ι → Set X) (h : ι) : Continuous (strategyErr S h) :=
  (lipschitzWith_strategyErr S h).continuous

lemma continuous_menuPointErr (S : ι → Set X) (T : Finset ι) (hT : T.Nonempty) :
    Continuous (menuPointErr S T hT) :=
  (lipschitzWith_menuPointErr S T hT).continuous

lemma continuous_infDist_globalClosure (S : ι → Set X) :
    Continuous (fun x => Metric.infDist x (globalClosure S)) :=
  (lipschitzWith_infDist_globalClosure S).continuous

/-- Attainment of the maximum in `menuErr` on a nonempty compact test set `K`. -/
theorem exists_max_menuPointErr (S : ι → Set X) {K : Set X} (hK : IsCompact K)
    (hKne : K.Nonempty) (T : Finset ι) (hT : T.Nonempty) :
    ∃ x ∈ K, menuPointErr S T hT x = menuErr S K T hT ∧
      ∀ y ∈ K, menuPointErr S T hT y ≤ menuErr S K T hT := by
  obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn hKne (continuous_menuPointErr S T hT).continuousOn
  have hbdd : BddAbove (menuPointErr S T hT '' K) :=
    (hK.image (continuous_menuPointErr S T hT)).bddAbove
  have hne : (menuPointErr S T hT '' K).Nonempty := hKne.image _
  have heq : menuPointErr S T hT x = menuErr S K T hT := by
    apply le_antisymm
    · exact le_csSup hbdd ⟨x, hxK, rfl⟩
    · exact csSup_le hne (by rintro _ ⟨y, hyK, rfl⟩; exact hmax hyK)
  exact ⟨x, hxK, heq, fun y hyK => heq ▸ hmax hyK⟩

/-- Attainment of the maximum in `W_inf` on a nonempty compact test set `K`. -/
theorem exists_max_infDist_globalClosure (S : ι → Set X) {K : Set X} (hK : IsCompact K)
    (hKne : K.Nonempty) :
    ∃ x ∈ K, Metric.infDist x (globalClosure S) = W_inf S K ∧
      ∀ y ∈ K, Metric.infDist y (globalClosure S) ≤ W_inf S K := by
  obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn hKne (continuous_infDist_globalClosure S).continuousOn
  have hbdd : BddAbove ((fun x => Metric.infDist x (globalClosure S)) '' K) :=
    (hK.image (continuous_infDist_globalClosure S)).bddAbove
  have hne : ((fun x => Metric.infDist x (globalClosure S)) '' K).Nonempty := hKne.image _
  have heq : Metric.infDist x (globalClosure S) = W_inf S K := by
    apply le_antisymm
    · exact le_csSup hbdd ⟨x, hxK, rfl⟩
    · exact csSup_le hne (by rintro _ ⟨y, hyK, rfl⟩; exact hmax hyK)
  exact ⟨x, hxK, heq, fun y hyK => heq ▸ hmax hyK⟩

lemma menuPointErr_le_menuErr (S : ι → Set X) {K : Set X} (hK : IsCompact K)
    (T : Finset ι) (hT : T.Nonempty) {x : X} (hx : x ∈ K) :
    menuPointErr S T hT x ≤ menuErr S K T hT :=
  le_csSup (hK.image (continuous_menuPointErr S T hT)).bddAbove ⟨x, hx, rfl⟩

lemma menuErr_le_iff (S : ι → Set X) {K : Set X} (hKne : K.Nonempty)
    (T : Finset ι) (hT : T.Nonempty) (t : ℝ) (hK : IsCompact K) :
    menuErr S K T hT ≤ t ↔ ∀ x ∈ K, menuPointErr S T hT x ≤ t := by
  constructor
  · intro h x hx
    exact (menuPointErr_le_menuErr S hK T hT hx).trans h
  · intro h
    exact csSup_le (hKne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

lemma menuErr_nonneg (S : ι → Set X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (T : Finset ι) (hT : T.Nonempty) :
    0 ≤ menuErr S K T hT := by
  obtain ⟨x, hx⟩ := hKne
  exact (menuPointErr_nonneg S T hT x).trans (menuPointErr_le_menuErr S hK T hT hx)

lemma W_inf_nonneg (S : ι → Set X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) :
    0 ≤ W_inf S K := by
  obtain ⟨x, hx⟩ := hKne
  exact Metric.infDist_nonneg.trans
    (le_csSup (hK.image (continuous_infDist_globalClosure S)).bddAbove ⟨x, hx, rfl⟩)

lemma W_inf_le_menuErr (S : ι → Set X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hS : ∀ h, (S h).Nonempty) (T : Finset ι) (hT : T.Nonempty) :
    W_inf S K ≤ menuErr S K T hT := by
  apply csSup_le (hKne.image _)
  rintro _ ⟨x, hxK, rfl⟩
  exact (infDist_globalClosure_le_menuPointErr S T hT x hS).trans
    (menuPointErr_le_menuErr S hK T hT hxK)

lemma W_set_nonempty [Nonempty ι] (S : ι → Set X) (K : Set X) {j : ℕ} (hj : 1 ≤ j) :
    { r : ℝ | ∃ (T : Finset ι) (hT : T.Nonempty), T.card ≤ j ∧ r = menuErr S K T hT }.Nonempty := by
  obtain ⟨h₀⟩ := ‹Nonempty ι›
  exact ⟨menuErr S K {h₀} (Finset.singleton_nonempty h₀), {h₀},
    Finset.singleton_nonempty h₀, by simpa using hj, rfl⟩

lemma W_set_bddBelow (S : ι → Set X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty) (j : ℕ) :
    BddBelow { r : ℝ | ∃ (T : Finset ι) (hT : T.Nonempty), T.card ≤ j ∧ r = menuErr S K T hT } := by
  refine ⟨0, ?_⟩
  rintro r ⟨T, hT, -, rfl⟩
  exact menuErr_nonneg S hK hKne T hT

lemma W_le_menuErr (S : ι → Set X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    {j : ℕ} (T : Finset ι) (hT : T.Nonempty) (hcard : T.card ≤ j) :
    W S K j ≤ menuErr S K T hT :=
  csInf_le (W_set_bddBelow S hK hKne j) ⟨T, hT, hcard, rfl⟩

lemma W_inf_le_W [Nonempty ι] (S : ι → Set X) {K : Set X} (hK : IsCompact K)
    (hKne : K.Nonempty) (hS : ∀ h, (S h).Nonempty) {j : ℕ} (hj : 1 ≤ j) :
    W_inf S K ≤ W S K j := by
  apply le_csInf (W_set_nonempty S K hj)
  rintro r ⟨T, hT, -, rfl⟩
  exact W_inf_le_menuErr S hK hKne hS T hT

/-- Monotonicity: `W_{j₂} ≤ W_{j₁}` whenever `1 ≤ j₁ ≤ j₂`. -/
theorem W_antitone [Nonempty ι] (S : ι → Set X) {K : Set X} (hK : IsCompact K)
    (hKne : K.Nonempty) {j₁ j₂ : ℕ} (hj₁ : 1 ≤ j₁) (hle : j₁ ≤ j₂) :
    W S K j₂ ≤ W S K j₁ := by
  apply csInf_le_csInf (W_set_bddBelow S hK hKne j₂) (W_set_nonempty S K hj₁)
  rintro r ⟨T, hT, hcard, rfl⟩
  exact ⟨T, hT, hcard.trans hle, rfl⟩

/-- Even for infinitely many strategies, `W_j ↓ W_∞` as `j → ∞`. -/
theorem tendsto_W_atTop [Nonempty ι] (S : ι → Set X) {K : Set X} (hK : IsCompact K)
    (hKne : K.Nonempty) (hS : ∀ h, (S h).Nonempty) :
    Filter.Tendsto (fun j => W S K j) Filter.atTop (nhds (W_inf S K)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hcover : K ⊆ ⋃ h : ι, { x : X | strategyErr S h x < W_inf S K + ε / 2 } := by
    intro x hxK
    have hinf_le : Metric.infDist x (globalClosure S) ≤ W_inf S K :=
      le_csSup (hK.image (continuous_infDist_globalClosure S)).bddAbove ⟨x, hxK, rfl⟩
    have hU_ne : (⋃ h, S h).Nonempty := by
      obtain ⟨h₀⟩ := ‹Nonempty ι›
      obtain ⟨y, hy⟩ := hS h₀
      exact ⟨y, Set.mem_iUnion.mpr ⟨h₀, hy⟩⟩
    have hlt : Metric.infDist x (⋃ h, S h) < W_inf S K + ε / 2 := by
      rw [← Metric.infDist_closure]
      change Metric.infDist x (globalClosure S) < W_inf S K + ε / 2
      linarith
    obtain ⟨y, hyU, hdist⟩ := (Metric.infDist_lt_iff hU_ne).mp hlt
    obtain ⟨h, hyh⟩ := Set.mem_iUnion.mp hyU
    refine Set.mem_iUnion.mpr ⟨h, ?_⟩
    show strategyErr S h x < W_inf S K + ε / 2
    rw [strategyErr_eq_infDist_S]
    exact (Metric.infDist_le_dist_of_mem hyh).trans_lt hdist
  have hopen : ∀ h : ι, IsOpen { x : X | strategyErr S h x < W_inf S K + ε / 2 } :=
    fun h => isOpen_lt (continuous_strategyErr S h) continuous_const
  obtain ⟨T, hTK⟩ := hK.elim_finite_subcover _ hopen hcover
  have hTne : T.Nonempty := by
    obtain ⟨x, hxK⟩ := hKne
    obtain ⟨h, hhT, -⟩ := Set.mem_iUnion₂.mp (hTK hxK)
    exact ⟨h, hhT⟩
  refine ⟨max 1 T.card, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := le_of_max_le_left hj
  have hcard : T.card ≤ j := le_of_max_le_right hj
  have hlo : W_inf S K ≤ W S K j := W_inf_le_W S hK hKne hS hj1
  have hhi : W S K j ≤ W_inf S K + ε / 2 := by
    refine (W_le_menuErr S hK hKne T hTne hcard).trans ?_
    rw [menuErr_le_iff S hKne T hTne _ hK]
    intro x hxK
    obtain ⟨h, hhT, hlt⟩ := Set.mem_iUnion₂.mp (hTK hxK)
    exact (Finset.inf'_le (f := fun h => strategyErr S h x) hhT).trans hlt.le
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end BasicProperties

section Examples

/-- Non-attainment example from §1: `K = [0, 1]`, `S_i = [0, 1 - 1/(i+1)]` has `W_1 = 0`
yet no closed member `B_i` contains `K`. -/
theorem nonattainment_example :
    let K : Set ℝ := Set.Icc 0 1
    let S : ℕ → Set ℝ := fun i => Set.Icc 0 (1 - 1 / ((i : ℝ) + 1))
    W S K 1 = 0 ∧ ∀ i : ℕ, ¬ K ⊆ closedAttainable S i := by
  intro K S
  have hK : IsCompact K := isCompact_Icc
  have hKne : K.Nonempty := ⟨0, by simp [K]⟩
  constructor
  · apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
      have hT : ({n} : Finset ℕ).Nonempty := Finset.singleton_nonempty n
      refine (W_le_menuErr S hK hKne {n} hT (by simp)).trans ?_
      rw [menuErr_le_iff S hKne {n} hT ε hK]
      intro x hxK
      simp only [menuPointErr, Finset.inf'_singleton, strategyErr_eq_infDist_S]
      set a : ℝ := 1 - 1 / ((n : ℝ) + 1)
      have ha0 : 0 ≤ a := by
        have hpos : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
        have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hpos (by linarith)
        linarith
      by_cases hxa : x ≤ a
      · have hxS : x ∈ S n := ⟨hxK.1, hxa⟩
        rw [Metric.infDist_zero_of_mem hxS]
        exact hε.le
      · push Not at hxa
        have haS : a ∈ S n := ⟨ha0, le_rfl⟩
        calc Metric.infDist x (S n) ≤ dist x a := Metric.infDist_le_dist_of_mem haS
          _ = |x - a| := Real.dist_eq x a
          _ = x - a := abs_of_pos (sub_pos.mpr hxa)
          _ ≤ 1 - a := by linarith [hxK.2]
          _ = 1 / ((n : ℝ) + 1) := by ring
          _ ≤ ε := hn.le
    · apply le_csInf (W_set_nonempty S K le_rfl)
      rintro r ⟨T, hT, -, rfl⟩
      exact menuErr_nonneg S hK hKne T hT
  · intro i hsub
    have h1 : (1 : ℝ) ∈ closedAttainable S i := hsub (by simp [K])
    rw [closedAttainable, isClosed_Icc.closure_eq] at h1
    have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    linarith [h1.2]

/-- Arbitrary split example from §1: on `ℝ` with `K = {-1, 1}`, a single identity strategy
`S_0 = ℝ` gives `Γ = 0`, while splitting at `0` into `(-∞, 0]` and `[0, ∞)` gives `Γ = 1`. -/
theorem arbitrary_split_example :
    let K : Set ℝ := {-1, 1}
    let S_single : Unit → Set ℝ := fun _ => Set.univ
    let S_split : Bool → Set ℝ := fun b => if b then Set.Ici 0 else Set.Iic 0
    Gamma S_single K = 0 ∧ Gamma S_split K = 1 := by
  intro K S_single S_split
  have hK : IsCompact K := (Set.finite_singleton (1 : ℝ)).insert (-1) |>.isCompact
  have hKne : K.Nonempty := ⟨1, by simp [K]⟩
  have hsingle_L : globalClosure S_single = Set.univ := by
    have hU : (⋃ _ : Unit, (Set.univ : Set ℝ)) = Set.univ := Set.iUnion_const Set.univ
    simp [globalClosure, S_single, hU]
  have hsingle_Winf : W_inf S_single K = 0 := by
    apply le_antisymm _ (W_inf_nonneg S_single hK hKne)
    apply csSup_le (hKne.image _)
    rintro _ ⟨x, -, rfl⟩
    dsimp only
    rw [hsingle_L, Metric.infDist_zero_of_mem (Set.mem_univ x)]
  have hsingle_W1 : W S_single K 1 = 0 := by
    apply le_antisymm
    · refine (W_le_menuErr S_single hK hKne {()} (Finset.singleton_nonempty ()) (by simp)).trans ?_
      rw [menuErr_le_iff S_single hKne {()} (Finset.singleton_nonempty ()) 0 hK]
      intro x _
      simp only [menuPointErr, Finset.inf'_singleton, strategyErr, closedAttainable, S_single,
        closure_univ]
      rw [Metric.infDist_zero_of_mem (Set.mem_univ x)]
    · apply le_csInf (W_set_nonempty S_single K le_rfl)
      rintro r ⟨T, hT, -, rfl⟩
      exact menuErr_nonneg S_single hK hKne T hT
  have hsplit_L : globalClosure S_split = Set.univ := by
    have hU : (⋃ b : Bool, S_split b) = Set.univ := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      rcases le_total 0 x with hx | hx
      · exact ⟨true, hx⟩
      · exact ⟨false, hx⟩
    simp [globalClosure, hU]
  have hsplit_Winf : W_inf S_split K = 0 := by
    apply le_antisymm _ (W_inf_nonneg S_split hK hKne)
    apply csSup_le (hKne.image _)
    rintro _ ⟨x, -, rfl⟩
    dsimp only
    rw [hsplit_L, Metric.infDist_zero_of_mem (Set.mem_univ x)]
  have hsplit_W1 : W S_split K 1 = 1 := by
    apply le_antisymm
    · refine (W_le_menuErr S_split hK hKne {true} (Finset.singleton_nonempty true) (by simp)).trans ?_
      rw [menuErr_le_iff S_split hKne {true} (Finset.singleton_nonempty true) 1 hK]
      intro x hxK
      simp only [menuPointErr, Finset.inf'_singleton, strategyErr_eq_infDist_S, S_split, ite_true]
      rcases hxK with rfl | rfl
      · calc Metric.infDist (-1 : ℝ) (Set.Ici 0) ≤ dist (-1 : ℝ) 0 :=
              Metric.infDist_le_dist_of_mem (le_rfl : (0 : ℝ) ∈ Set.Ici 0)
          _ = 1 := by norm_num
      · rw [Metric.infDist_zero_of_mem (by norm_num : (1 : ℝ) ∈ Set.Ici 0)]
        norm_num
    · apply le_csInf (W_set_nonempty S_split K le_rfl)
      rintro r ⟨T, hT, hcard, rfl⟩
      have hcard1 : T.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hT)
      obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp hcard1
      cases b
      · have h1K : (1 : ℝ) ∈ K := by simp [K]
        refine le_trans ?_ (menuPointErr_le_menuErr S_split hK {false} hT h1K)
        simp only [menuPointErr, Finset.inf'_singleton, strategyErr_eq_infDist_S, S_split,
          Bool.false_eq_true, ite_false]
        refine (Metric.le_infDist ⟨0, le_rfl⟩).mpr fun y hy => ?_
        rw [Real.dist_eq, abs_of_nonneg (by linarith [Set.mem_Iic.mp hy])]
        linarith [Set.mem_Iic.mp hy]
      · have hm1K : (-1 : ℝ) ∈ K := by simp [K]
        refine le_trans ?_ (menuPointErr_le_menuErr S_split hK {true} hT hm1K)
        simp only [menuPointErr, Finset.inf'_singleton, strategyErr_eq_infDist_S, S_split, ite_true]
        refine (Metric.le_infDist ⟨0, le_rfl⟩).mpr fun y hy => ?_
        rw [Real.dist_eq, abs_of_nonpos (by linarith [Set.mem_Ici.mp hy])]
        linarith [Set.mem_Ici.mp hy]
  simp [Gamma, E_fixed, hsingle_W1, hsingle_Winf, hsplit_W1, hsplit_Winf]

end Examples

end StructureCompetition
