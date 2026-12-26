module

public import StructureCompetition.SemiGeometry.Interior
public import StructureCompetition.SemiGeometry.Isolated
public import Mathlib.Tactic

@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric Polynomial
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section

section SemiDimCalculus
set_option linter.unusedSectionVars false

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem dimension_empty : dimension (∅ : Set E) = 0 := by
  have hempty : {n : ℕ | ShowsDim (∅ : Set E) n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, _, hx⟩
    rw [Set.image_empty, interior_empty] at hx
    exact hx
  unfold dimension
  rw [hempty]
  exact sSup_empty

theorem dimension_closure_le {S : Set E} (hS : Semi (fun x => x ∈ S)) :
    dimension (closure S) ≤ dimension S := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [dimension_empty]
  · rw [closure_dimension hS hne]

theorem dimension_subset_le {S T : Set E} (hsub : S ⊆ T) :
    dimension S ≤ dimension T := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [dimension_empty]; exact Nat.zero_le _
  · exact dim_mono hne hsub

theorem dimension_model_le (n : ℕ) (S : Set (Model n)) : dimension S ≤ n := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [dimension_empty]; exact Nat.zero_le n
  · have h := (realized hne).le_rank
    simpa [Model] using h

theorem showsDim_mono_dim {S : Set E} {m n : ℕ} (hmn : m ≤ n) (h : ShowsDim S n) :
    ShowsDim S m := by
  rcases h with ⟨g, x₀, hx₀⟩
  let π : Model n →ₗ[ℝ] Model m :=
    { toFun := fun w i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hmn⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let σ : Model m →ₗ[ℝ] Model n :=
    { toFun := fun u j => if hj : j.val < m then u ⟨j.val, hj⟩ else 0
      map_add' := fun u₁ u₂ => by
        ext j; dsimp
        by_cases hj : j.val < m <;> simp [hj]
      map_smul' := fun c u => by
        ext j; dsimp
        by_cases hj : j.val < m <;> simp [hj] }
  have hπσ : ∀ u : Model m, π (σ u) = u := by
    intro u; ext i
    change (if hj : i.val < m then u ⟨i.val, hj⟩ else 0) = u i
    simp [i.isLt]
  let U := interior (g '' S)
  let V : Set (Model m) := {u | x₀ + σ (u - π x₀) ∈ U}
  have hV_open : IsOpen V := by
    have hcont : Continuous (fun u : Model m => x₀ + σ (u - π x₀)) :=
      continuous_const.add
        (σ.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const))
    exact isOpen_interior.preimage hcont
  have hx₀V : π x₀ ∈ V := by
    change x₀ + σ (π x₀ - π x₀) ∈ U
    rw [sub_self, map_zero, add_zero]
    exact hx₀
  have hV_sub : V ⊆ (π.comp g) '' S := by
    intro u hu
    obtain ⟨s, hs, hgs⟩ := interior_subset (hu : x₀ + σ (u - π x₀) ∈ U)
    refine ⟨s, hs, ?_⟩
    change π (g s) = u
    rw [hgs, map_add, hπσ]
    abel
  exact ⟨π.comp g, ⟨π x₀, interior_maximal hV_sub hV_open hx₀V⟩⟩

theorem dimension_le_iff_not_showsDim_succ {S : Set E} {k : ℕ} :
    dimension S ≤ k ↔ ¬ ShowsDim S (k + 1) := by
  constructor
  · intro hk hsucc
    exact Nat.not_succ_le_self k ((ShowsDim.le hsucc).trans hk)
  · intro hnot
    rcases S.eq_empty_or_nonempty with rfl | hne
    · rw [dimension_empty]; exact Nat.zero_le k
    · apply csSup_le ⟨0, shows_zero hne⟩
      intro n hn
      by_contra hgt
      have hle : k + 1 ≤ n := by omega
      exact hnot (showsDim_mono_dim hle hn)

theorem dimension_union_le {A B : Set E} {k : ℕ}
    (hA : Semi (fun x => x ∈ A)) (hkA : dimension A ≤ k) (hkB : dimension B ≤ k) :
    dimension (A ∪ B) ≤ k := by
  rw [dimension_le_iff_not_showsDim_succ] at hkA hkB ⊢
  rintro ⟨g, hne⟩
  rw [Set.image_union] at hne
  obtain ⟨V, hV_sub, hV_open, hV_ne, hdisj⟩ :=
    uniform_patch (semi_image hA (PMap.linear g)) isOpen_interior hne
  rcases hdisj with hVA | hVd
  · exact hkA ⟨g, hV_ne.mono (interior_maximal hVA hV_open)⟩
  · have hVB : V ⊆ g '' B := fun y hy =>
      (interior_subset (hV_sub hy)).resolve_left (Set.disjoint_left.mp hVd hy)
    exact hkB ⟨g, hV_ne.mono (interior_maximal hVB hV_open)⟩

theorem dimension_biUnion_finset_le {ι : Type*} (s : Finset ι) (A : ι → Set E) {k : ℕ}
    (hsemi : ∀ i ∈ s, Semi (fun x => x ∈ A i))
    (hdim : ∀ i ∈ s, dimension (A i) ≤ k) :
    dimension (⋃ i ∈ s, A i) ≤ k := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, dimension_empty]
    exact Nat.zero_le k
  | @insert j s hjs ih =>
    rw [Finset.set_biUnion_insert]
    exact dimension_union_le (hsemi j (Finset.mem_insert_self j s))
      (hdim j (Finset.mem_insert_self j s))
      (ih (fun i hi => hsemi i (Finset.mem_insert_of_mem hi))
          (fun i hi => hdim i (Finset.mem_insert_of_mem hi)))

theorem dimension_iUnion_fintype_le {ι : Type*} [Fintype ι] (A : ι → Set E) {k : ℕ}
    (hsemi : ∀ i : ι, Semi (fun x => x ∈ A i))
    (hdim : ∀ i : ι, dimension (A i) ≤ k) :
    dimension (⋃ i : ι, A i) ≤ k := by
  have heq : (⋃ i : ι, A i) = ⋃ i ∈ (Finset.univ : Finset ι), A i := by simp
  rw [heq]
  exact dimension_biUnion_finset_le Finset.univ A (fun i _ => hsemi i) (fun i _ => hdim i)

theorem dimension_linear_image_le (L : E →ₗ[ℝ] F) (S : Set E) :
    dimension (L '' S) ≤ dimension S := by
  rw [dimension_le_iff_not_showsDim_succ]
  rintro ⟨g, hne⟩
  rw [← Set.image_comp] at hne
  have hS : ShowsDim S (dimension S + 1) := ⟨g.comp L, hne⟩
  exact Nat.not_succ_le_self (dimension S) (ShowsDim.le hS)

theorem dimension_linearEquiv (e : E ≃ₗ[ℝ] F) (S : Set E) :
    dimension (e '' S) = dimension S := by
  change dimension (e.toLinearMap '' S) = dimension S
  apply le_antisymm (dimension_linear_image_le e.toLinearMap S)
  have hpre : e.symm.toLinearMap '' (e.toLinearMap '' S) = S := by ext x; simp
  have hle := dimension_linear_image_le e.symm.toLinearMap (e.toLinearMap '' S)
  rwa [hpre] at hle

private lemma isOpen_fst_image {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {W : Set (X × Y)} (hW : IsOpen W) : IsOpen (Prod.fst '' W) :=
  isOpenMap_fst W hW

private lemma uniform_patch_finite_family {M : Type*}
    [NormedAddCommGroup M] [NormedSpace ℝ M] [FiniteDimensional ℝ M]
    {C : Set (Set M)} (hC_fin : C.Finite) (hC_semi : ∀ X ∈ C, Semi (fun y => y ∈ X))
    {O : Set M} (hO_open : IsOpen O) (hO_ne : O.Nonempty) :
    ∃ O' ⊆ O, IsOpen O' ∧ O'.Nonempty ∧ ∀ X ∈ C, O' ⊆ interior X ∨ Disjoint O' X := by
  induction C, hC_fin using Set.Finite.induction_on generalizing O with
  | empty =>
    exact ⟨O, Subset.rfl, hO_open, hO_ne, fun _ h => (Set.notMem_empty _ h).elim⟩
  | @insert X₀ C _ _ ih =>
    obtain ⟨O₁, hO₁_sub, hO₁_open, hO₁_ne, hX₀_case⟩ :=
      uniform_patch (hC_semi X₀ (Set.mem_insert X₀ C)) hO_open hO_ne
    obtain ⟨O₂, hO₂_sub, hO₂_open, hO₂_ne, hC_cases⟩ :=
      ih (fun X hX => hC_semi X (Set.mem_insert_of_mem X₀ hX)) hO₁_open hO₁_ne
    refine ⟨O₂, hO₂_sub.trans hO₁_sub, hO₂_open, hO₂_ne, fun X hX => ?_⟩
    rcases Set.mem_insert_iff.mp hX with rfl | hXC
    · rcases hX₀_case with hsub | hdisj
      · left; exact hO₂_sub.trans (interior_maximal hsub hO₁_open)
      · right; exact hdisj.mono_left hO₂_sub
    · exact hC_cases X hXC

private def alignNonzeroEquiv {k : ℕ} (v : Model (k + 1)) (j₀ : Fin (k + 1)) (hv : v j₀ ≠ 0) :
    Model (k + 1) ≃ₗ[ℝ] (Model k × ℝ) where
  toFun w :=
    (fun r => w (j₀.succAbove r) - (v (j₀.succAbove r) / v j₀) * w j₀, w j₀ / v j₀)
  map_add' w₁ w₂ := by
    apply Prod.ext
    · ext r; dsimp; ring
    · dsimp; ring
  map_smul' c w := by
    apply Prod.ext
    · ext r; dsimp; ring
    · dsimp; ring
  invFun us i :=
    if hlt : i.val < j₀.val then
      us.1 ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₀.isLt)⟩ + us.2 * v i
    else if _heq : i.val = j₀.val then
      us.2 * v j₀
    else
      us.1 ⟨i.val - 1, by omega⟩ + us.2 * v i
  left_inv w := by
    ext i
    dsimp only []
    by_cases hlt : i.val < j₀.val
    · simp only [hlt, ↓reduceDIte]
      have hsucc : j₀.succAbove ⟨i.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₀.isLt)⟩ = i := by
        ext; simp [Fin.succAbove, Fin.lt_def, hlt]
      rw [hsucc]; field_simp [hv]; ring
    · simp only [hlt, ↓reduceDIte]
      by_cases heq : i.val = j₀.val
      · have hij : i = j₀ := Fin.ext heq
        subst hij; simp [div_mul_cancel₀ _ hv]
      · simp only [heq, ↓reduceDIte]
        have hi_pos : 1 ≤ i.val := by omega
        let idx : Fin k := ⟨i.val - 1, by omega⟩
        have hidx_val : idx.val = i.val - 1 := rfl
        have hnot : ¬ (idx.castSucc < j₀) := by
          rw [Fin.lt_def, Fin.val_castSucc, hidx_val]; omega
        have hsucc : j₀.succAbove idx = i := by
          ext
          simp only [Fin.succAbove, hnot, ↓reduceIte, Fin.val_succ, hidx_val]
          omega
        change (w (j₀.succAbove idx) - v (j₀.succAbove idx) / v j₀ * w j₀) + w j₀ / v j₀ * v i = w i
        rw [hsucc]; field_simp [hv]; ring
  right_inv us := by
    rcases us with ⟨u, s⟩
    have hj0_self : (if hlt : j₀.val < j₀.val then
        u ⟨j₀.val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₀.isLt)⟩ + s * v j₀
      else if _heq : j₀.val = j₀.val then s * v j₀
      else u ⟨j₀.val - 1, by omega⟩ + s * v j₀) = s * v j₀ := by
      simp
    apply Prod.ext
    · ext r
      dsimp only []
      rw [hj0_self]
      by_cases hr : r.val < j₀.val
      · have hcast : r.castSucc < j₀ := by simp [Fin.lt_def, hr]
        have hval : (j₀.succAbove r).val = r.val := by simp [Fin.succAbove, hcast]
        have hlt : (j₀.succAbove r).val < j₀.val := by omega
        simp only [hlt, ↓reduceDIte]
        have hr_eq : (⟨(j₀.succAbove r).val, Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ j₀.isLt)⟩ : Fin k) = r :=
          Fin.ext hval
        rw [hr_eq]; field_simp [hv]; ring
      · have hnot_cast : ¬ (r.castSucc < j₀) := by simp [Fin.lt_def]; omega
        have hval : (j₀.succAbove r).val = r.val + 1 := by simp [Fin.succAbove, hnot_cast]
        have hnot_lt : ¬ ((j₀.succAbove r).val < j₀.val) := by omega
        have hnot_eq : ¬ ((j₀.succAbove r).val = j₀.val) := by omega
        simp only [hnot_lt, hnot_eq, ↓reduceDIte]
        have hr_eq : (⟨(j₀.succAbove r).val - 1, by omega⟩ : Fin k) = r := by
          ext; change (j₀.succAbove r).val - 1 = r.val; omega
        rw [hr_eq]; field_simp [hv]; ring
    · dsimp only []
      rw [hj0_self]
      exact mul_div_cancel_right₀ s hv

private lemma alignNonzeroEquiv_apply_self {k : ℕ} (v : Model (k + 1)) (j₀ : Fin (k + 1))
    (hv : v j₀ ≠ 0) :
    alignNonzeroEquiv v j₀ hv v = (0, 1) := by
  apply Prod.ext
  · ext r
    change v (j₀.succAbove r) - (v (j₀.succAbove r) / v j₀) * v j₀ = 0
    rw [div_mul_cancel₀ _ hv, sub_self]
  · change v j₀ / v j₀ = 1
    exact div_self hv

/-- **Key Fiber-Uniqueness Dimension Theorem**:
Any semialgebraic relation `Γ ⊆ E × ℝ` over `S ⊆ E` whose vertical fibers `{t | (x, t) ∈ Γ}`
are subsingletons satisfies `dimension Γ ≤ dimension S`. -/
theorem dimension_subsingleton_fiber_le {S : Set E} {Γ : Set (E × ℝ)}
    (hS : Semi (fun x => x ∈ S)) (_hΓ : Semi (fun z => z ∈ Γ))
    (hsub : Prod.fst '' Γ ⊆ S)
    (huniq : ∀ x : E, {t : ℝ | (x, t) ∈ Γ}.Subsingleton) :
    dimension Γ ≤ dimension S := by
  let k := dimension S
  rw [dimension_le_iff_not_showsDim_succ]
  rintro ⟨L, hne⟩
  let v : Model (k + 1) := L (0, 1)
  by_cases hv0 : v = 0
  · let A : E →ₗ[ℝ] Model (k + 1) := L.comp (LinearMap.inl ℝ E ℝ)
    have himg : L '' Γ ⊆ A '' S := by
      rintro _ ⟨⟨x, t⟩, hxt, rfl⟩
      have hdecomp : (x, t) = LinearMap.inl ℝ E ℝ x + t • ((0 : E), (1 : ℝ)) := by simp
      have hLx : L (x, t) = A x := by
        rw [hdecomp, map_add, map_smul]
        change A x + t • v = A x
        rw [hv0, smul_zero, add_zero]
      rw [hLx]
      exact ⟨x, hsub ⟨(x, t), hxt, rfl⟩, rfl⟩
    have hSA : ShowsDim S (k + 1) := ⟨A, hne.mono (interior_mono himg)⟩
    exact Nat.not_succ_le_self k (ShowsDim.le hSA)
  · have hex_j : ∃ j₀ : Fin (k + 1), v j₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hv0 (funext hall)
    obtain ⟨j₀, hvj⟩ := hex_j
    let M := alignNonzeroEquiv v j₀ hvj
    let ML : (E × ℝ) →ₗ[ℝ] (Model k × ℝ) := M.toLinearMap.comp L
    let A : E →ₗ[ℝ] Model k := (LinearMap.fst ℝ (Model k) ℝ).comp
      (ML.comp (LinearMap.inl ℝ E ℝ))
    let α : E →ₗ[ℝ] ℝ := (LinearMap.snd ℝ (Model k) ℝ).comp
      (ML.comp (LinearMap.inl ℝ E ℝ))
    have hML_eq : ∀ x : E, ∀ t : ℝ, ML (x, t) = (A x, α x + t) := by
      intro x t
      have hdecomp : (x, t) = LinearMap.inl ℝ E ℝ x + t • ((0 : E), (1 : ℝ)) := by simp
      have hMv : ML (0, 1) = (0, 1) := alignNonzeroEquiv_apply_self v j₀ hvj
      calc ML (x, t)
          = ML (LinearMap.inl ℝ E ℝ x) + t • ML (0, 1) := by rw [hdecomp, map_add, map_smul]
        _ = (A x, α x) + t • ((0 : Model k), (1 : ℝ)) := by rw [hMv]; rfl
        _ = (A x, α x + t) := by simp
    let W : Set (Model k × ℝ) := interior (ML '' Γ)
    have hW_ne : W.Nonempty := by
      have hopen : IsOpen (M '' interior (L '' Γ)) :=
        M.toContinuousLinearEquiv.isOpenMap _ isOpen_interior
      have hsubM : M '' interior (L '' Γ) ⊆ ML '' Γ := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨z, hz, rfl⟩ := interior_subset hw
        exact ⟨z, hz, rfl⟩
      exact (hne.image M).mono (interior_maximal hsubM hopen)
    let d := Module.finrank ℝ E
    have hPi_no_int : ∀ i : Fin d, ¬ (interior ((A.prod (coord i)) '' S)).Nonempty := by
      intro i hint
      exact Nat.lt_irrefl k (increase A (coord i) hint)
    have hstrips_fin : ∀ i : Fin d, ∃ C : Set (Set (Model k × ℝ)),
        C.Finite ∧ ⋃₀ C = (A.prod (coord i)) '' S ∧ ∀ U ∈ C, Strip U := by
      intro i
      exact (strips (semi_image hS (PMap.linear (A.prod (coord i))))).finite
    choose C_fam hC_fin hC_sUnion hC_strip using hstrips_fin
    let BaseFam : Set (Set (Model k)) :=
      ⋃ i : Fin d, (fun U : Set (Model k × ℝ) => Prod.fst '' U) '' C_fam i
    have hBase_fin : BaseFam.Finite :=
      Set.finite_iUnion fun i => (hC_fin i).image _
    have hBase_semi : ∀ X ∈ BaseFam, Semi (fun y => y ∈ X) := by
      intro X hX
      rw [Set.mem_iUnion] at hX
      obtain ⟨i, U, hUC, rfl⟩ := hX
      exact (hC_strip i U hUC).1.project_fst
    have hO₀_open : IsOpen (Prod.fst '' W) := isOpen_fst_image isOpen_interior
    have hO₀_ne : (Prod.fst '' W).Nonempty := hW_ne.image Prod.fst
    obtain ⟨O_star, hO_sub, _hO_open, ⟨y₀, hy₀O⟩, hO_cases⟩ :=
      uniform_patch_finite_family hBase_fin hBase_semi hO₀_open hO₀_ne
    have hcoord_fin : ∀ i : Fin d, {t : ℝ | (y₀, t) ∈ (A.prod (coord i)) '' S}.Finite := by
      intro i
      have hcov : {t : ℝ | (y₀, t) ∈ (A.prod (coord i)) '' S} =
          ⋃ U ∈ C_fam i, {t : ℝ | (y₀, t) ∈ U} := by
        rw [← hC_sUnion i]
        ext t; simp [Set.mem_sUnion]
      rw [hcov]
      refine (hC_fin i).biUnion fun U hUC => ?_
      have hX_mem : Prod.fst '' U ∈ BaseFam :=
        Set.mem_iUnion.mpr ⟨i, U, hUC, rfl⟩
      have hU_strip := hC_strip i U hUC
      have hU_noint : ¬ (interior U).Nonempty := by
        intro hint
        apply hPi_no_int i
        have hU_sub : U ⊆ (A.prod (coord i)) '' S := by
          rw [← hC_sUnion i]; exact Set.subset_sUnion_of_mem hUC
        exact hint.mono (interior_mono hU_sub)
      rcases hO_cases (Prod.fst '' U) hX_mem with hin_int | hdisj
      · apply Set.Subsingleton.finite
        intro t₁ ht₁ t₂ ht₂
        exact fiber_unique hU_strip.2.1 hU_strip.2.2 interior_subset isOpen_interior
          (hin_int hy₀O) hU_noint ht₁ ht₂
      · have hemp : {t : ℝ | (y₀, t) ∈ U} = ∅ := by
          ext t
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          intro hyt
          exact Set.disjoint_left.mp hdisj hy₀O ⟨(y₀, t), hyt, rfl⟩
        rw [hemp]
        exact Set.finite_empty
    have hS_fiber_fin : {x : E | x ∈ S ∧ A x = y₀}.Finite := by
      let Box : Set (Fin d → ℝ) := Set.pi Set.univ (fun i => {t : ℝ | (y₀, t) ∈ (A.prod (coord i)) '' S})
      have hBox_fin : Box.Finite := Set.Finite.pi fun i => hcoord_fin i
      have hmap : (coords E) '' {x : E | x ∈ S ∧ A x = y₀} ⊆ Box := by
        rintro _ ⟨x, ⟨hxS, hAx⟩, rfl⟩ i -
        exact ⟨x, hxS, Prod.ext hAx rfl⟩
      exact (hBox_fin.subset hmap).of_finite_image (coords E).injective.injOn
    have hΓ_val_fin : {s : ℝ | (y₀, s) ∈ ML '' Γ}.Finite := by
      classical
      let valOf : E → ℝ := fun x =>
        if h : ∃ t : ℝ, (x, t) ∈ Γ then α x + Classical.choose h else 0
      have hsub_val : {s : ℝ | (y₀, s) ∈ ML '' Γ} ⊆ valOf '' {x : E | x ∈ S ∧ A x = y₀} := by
        rintro s ⟨⟨x, t⟩, hxt, hML⟩
        rw [hML_eq] at hML
        obtain ⟨hAx, rfl⟩ := Prod.mk.inj hML
        refine ⟨x, ⟨hsub ⟨(x, t), hxt, rfl⟩, hAx⟩, ?_⟩
        have hex : ∃ t' : ℝ, (x, t') ∈ Γ := ⟨t, hxt⟩
        dsimp only [valOf]
        simp only [hex, ↓reduceDIte]
        have heq_t : Classical.choose hex = t := huniq x (Classical.choose_spec hex) hxt
        rw [heq_t]
      exact (hS_fiber_fin.image valOf).subset hsub_val
    obtain ⟨⟨y₀', s₀⟩, hysW, hy_eq⟩ := hO_sub hy₀O
    dsimp only [] at hy_eq
    subst hy_eq
    have hopen_slice : IsOpen {s : ℝ | (y₀', s) ∈ W} :=
      isOpen_interior.preimage (continuous_const.prodMk continuous_id)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen_slice s₀ hysW
    let seq : ℕ → ℝ := fun m => s₀ + r / ((m : ℝ) + 2)
    have hseq_mem : Set.range seq ⊆ {s : ℝ | (y₀', s) ∈ ML '' Γ} := by
      rintro _ ⟨m, rfl⟩
      have hden_pos : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hball : seq m ∈ Metric.ball s₀ r := by
        rw [Metric.mem_ball, Real.dist_eq]
        dsimp only [seq]
        rw [add_sub_cancel_left, abs_of_pos (div_pos hr_pos hden_pos), div_lt_iff₀ hden_pos]
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        nlinarith only [hr_pos, hm0]
      have hmemW : (y₀', seq m) ∈ interior (ML '' Γ) := hr_sub hball
      exact (interior_subset hmemW : (y₀', seq m) ∈ ML '' Γ)
    have hseq_inj : Function.Injective seq := by
      intro m₁ m₂ heq
      dsimp only [seq] at heq
      have hdiv : r / ((m₁ : ℝ) + 2) = r / ((m₂ : ℝ) + 2) := by linarith only [heq]
      have hd1 : ((m₁ : ℝ) + 2) ≠ 0 := by positivity
      have hd2 : ((m₂ : ℝ) + 2) ≠ 0 := by positivity
      have hne_r : r ≠ 0 := hr_pos.ne'
      field_simp [hd1, hd2, hne_r] at hdiv
      have hcast : (m₁ : ℝ) = (m₂ : ℝ) := by linarith only [hdiv]
      exact Nat.cast_injective hcast
    exact (Set.infinite_range_of_injective hseq_inj) (hΓ_val_fin.subset hseq_mem)

theorem dimension_unique_fiber_model_le :
    ∀ (m : ℕ) {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      {S : Set E₀} {Γ : Set (E₀ × Model m)},
      Semi (fun x => x ∈ S) → Semi (fun z => z ∈ Γ) →
      Prod.fst '' Γ ⊆ S →
      (∀ x : E₀, {y : Model m | (x, y) ∈ Γ}.Subsingleton) →
      dimension Γ ≤ dimension S
  | 0, E₀, _, _, _, S, Γ, _hS, _hΓ, hsub, _ => by
      let σ : E₀ →ₗ[ℝ] E₀ × Model 0 := LinearMap.inl ℝ E₀ (Model 0)
      have hΓ_eq : Γ ⊆ σ '' S := by
        rintro ⟨x, y⟩ hxy
        have hy0 : y = 0 := Subsingleton.elim y 0
        subst hy0
        exact ⟨x, hsub ⟨(x, 0), hxy, rfl⟩, rfl⟩
      exact (dimension_subset_le hΓ_eq).trans (dimension_linear_image_le σ S)
  | m + 1, E₀, _, _, _, S, Γ, hS, hΓ, hsub, huniq => by
      let j := joinCoord m
      let e : ((E₀ × Model m) × ℝ) ≃ₗ[ℝ] (E₀ × Model (m + 1)) :=
        { toFun := fun z => (z.1.1, j (z.1.2, z.2))
          map_add' := fun z₁ z₂ => by
            apply Prod.ext
            · rfl
            · change j ((z₁.1.2, z₁.2) + (z₂.1.2, z₂.2)) = j (z₁.1.2, z₁.2) + j (z₂.1.2, z₂.2)
              exact map_add j _ _
          map_smul' := fun c z => by
            apply Prod.ext
            · rfl
            · change j (c • (z.1.2, z.2)) = c • j (z.1.2, z.2)
              exact map_smul j c _
          invFun := fun w => ((w.1, (j.symm w.2).1), (j.symm w.2).2)
          left_inv := fun ⟨⟨x, u⟩, t⟩ => by simp
          right_inv := fun ⟨x, y⟩ => by simp }
      let Γ' : Set ((E₀ × Model m) × ℝ) := {z | e z ∈ Γ}
      have hΓ'_semi : Semi (fun z => z ∈ Γ') := hΓ.preimage (PMap.linear e.toLinearMap)
      let Base_m : Set (E₀ × Model m) := Prod.fst '' Γ'
      have hBase_semi : Semi (fun w => w ∈ Base_m) := hΓ'_semi.project_fst
      have hBase_sub : Prod.fst '' Base_m ⊆ S := by
        rintro _ ⟨⟨x, u⟩, ⟨⟨⟨x', u'⟩, t⟩, hz, heq⟩, rfl⟩
        have hx : x' = x := (Prod.mk.inj heq).1
        have hu : u' = u := (Prod.mk.inj heq).2
        subst hx; subst hu
        exact hsub ⟨e ((x', u'), t), hz, rfl⟩
      have hBase_uniq : ∀ x : E₀, {u : Model m | (x, u) ∈ Base_m}.Subsingleton := by
        intro x u₁ ⟨⟨⟨x₁, u₁'⟩, t₁⟩, hz₁, he₁⟩ u₂ ⟨⟨⟨x₂, u₂'⟩, t₂⟩, hz₂, he₂⟩
        have hx1 : x₁ = x := (Prod.mk.inj he₁).1
        have hu1 : u₁' = u₁ := (Prod.mk.inj he₁).2
        have hx2 : x₂ = x := (Prod.mk.inj he₂).1
        have hu2 : u₂' = u₂ := (Prod.mk.inj he₂).2
        rw [hx1, hu1] at hz₁
        rw [hx2, hu2] at hz₂
        have hj_eq : j (u₁, t₁) = j (u₂, t₂) := huniq x hz₁ hz₂
        exact (Prod.mk.inj (j.injective hj_eq)).1
      have hΓ'_uniq : ∀ w : E₀ × Model m, {t : ℝ | (w, t) ∈ Γ'}.Subsingleton := by
        rintro ⟨x, u⟩ t₁ ht₁ t₂ ht₂
        have hj_eq : j (u, t₁) = j (u, t₂) := huniq x ht₁ ht₂
        exact (Prod.mk.inj (j.injective hj_eq)).2
      have h1 : dimension Γ' ≤ dimension Base_m :=
        dimension_subsingleton_fiber_le hBase_semi hΓ'_semi Subset.rfl hΓ'_uniq
      have h2 : dimension Base_m ≤ dimension S :=
        dimension_unique_fiber_model_le m hS hBase_semi hBase_sub hBase_uniq
      have hΓ_im : e '' Γ' = Γ := by
        ext ⟨x, y⟩
        simp only [Set.mem_image, Γ', Set.mem_ofPred_eq]
        exact ⟨by rintro ⟨z, hz, hez⟩; rwa [← hez], fun h => ⟨e.symm (x, y), by simpa using h, by simp⟩⟩
      rw [← hΓ_im, dimension_linearEquiv e Γ']
      exact h1.trans h2

theorem dimension_unique_fiber_le {S : Set E} {Γ : Set (E × F)}
    (hS : Semi (fun x => x ∈ S)) (hΓ : Semi (fun z => z ∈ Γ))
    (hsub : Prod.fst '' Γ ⊆ S)
    (huniq : ∀ x : E, {y : F | (x, y) ∈ Γ}.Subsingleton) :
    dimension Γ ≤ dimension S := by
  let fm := fromModel F
  let e : (E × Model (Module.finrank ℝ F)) ≃ₗ[ℝ] (E × F) :=
    { toFun := fun z => (z.1, fm z.2)
      map_add' := fun z₁ z₂ => Prod.ext rfl (map_add fm _ _)
      map_smul' := fun c z => Prod.ext rfl (map_smul fm c _)
      invFun := fun w => (w.1, fm.symm w.2)
      left_inv := fun ⟨x, u⟩ => by simp
      right_inv := fun ⟨x, y⟩ => by simp }
  let Γ_m : Set (E × Model (Module.finrank ℝ F)) := {z | e z ∈ Γ}
  have hΓ_m_semi : Semi (fun z => z ∈ Γ_m) := hΓ.preimage (PMap.linear e.toLinearMap)
  have hsub_m : Prod.fst '' Γ_m ⊆ S := by
    rintro _ ⟨⟨x, u⟩, hxu, rfl⟩
    exact hsub ⟨(x, fm u), hxu, rfl⟩
  have huniq_m : ∀ x : E, {u : Model (Module.finrank ℝ F) | (x, u) ∈ Γ_m}.Subsingleton := by
    intro x u₁ hu₁ u₂ hu₂
    exact fm.injective (huniq x hu₁ hu₂)
  have hle := dimension_unique_fiber_model_le (Module.finrank ℝ F) hS hΓ_m_semi hsub_m huniq_m
  have himg : e '' Γ_m = Γ := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Γ_m, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨z, hz, hez⟩; rwa [← hez], fun h => ⟨e.symm (x, y), by simpa using h, by simp⟩⟩
  rw [← himg, dimension_linearEquiv e Γ_m]
  exact hle

theorem dimension_pmap_image_le {S : Set E} (hS : Semi (fun x => x ∈ S))
    {f : E → F} (hf : PMap f) :
    dimension (f '' S) ≤ dimension S := by
  let Γ : Set (E × F) := {z | z.1 ∈ S ∧ z.2 = f z.1}
  have hΓ_semi : Semi (fun z => z ∈ Γ) :=
    (hS.preimage PMap.fst).and (semi_eq PMap.snd (hf.comp PMap.fst))
  have hsub : Prod.fst '' Γ ⊆ S := by
    rintro _ ⟨⟨x, _⟩, ⟨hx, _⟩, rfl⟩; exact hx
  have huniq : ∀ x : E, {y : F | (x, y) ∈ Γ}.Subsingleton := by
    intro x y₁ hy₁ y₂ hy₂; exact hy₁.2.trans hy₂.2.symm
  have himg : (LinearMap.snd ℝ E F) '' Γ = f '' S := by
    ext y
    simp only [LinearMap.snd_apply, Set.mem_image, Γ, Set.mem_ofPred_eq]
    exact ⟨by rintro ⟨⟨x, y'⟩, ⟨hx, hy'⟩, heq⟩; exact ⟨x, hx, hy'.symm.trans heq⟩,
      by rintro ⟨x, hx, rfl⟩; exact ⟨(x, f x), ⟨hx, rfl⟩, rfl⟩⟩
  rw [← himg]
  exact (dimension_linear_image_le (LinearMap.snd ℝ E F) Γ).trans
    (dimension_unique_fiber_le hS hΓ_semi hsub huniq)

theorem dimension_prod_univ_real_le (S : Set E) :
    dimension (S ×ˢ (Set.univ : Set ℝ)) ≤ dimension S + 1 := by
  let k := dimension S
  rw [dimension_le_iff_not_showsDim_succ]
  rintro ⟨L, hne⟩
  let v : Model (k + 2) := L (0, 1)
  by_cases hv0 : v = 0
  · let A : E →ₗ[ℝ] Model (k + 2) := L.comp (LinearMap.inl ℝ E ℝ)
    have himg : L '' (S ×ˢ Set.univ) ⊆ A '' S := by
      rintro _ ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩
      have hdecomp : (x, t) = LinearMap.inl ℝ E ℝ x + t • ((0 : E), (1 : ℝ)) := by simp
      have hLx : L (x, t) = A x := by
        rw [hdecomp, map_add, map_smul]; change A x + t • v = A x; rw [hv0, smul_zero, add_zero]
      exact ⟨x, hx, hLx.symm⟩
    have hSA : ShowsDim S (k + 2) := ⟨A, hne.mono (interior_mono himg)⟩
    have hle := ShowsDim.le hSA
    omega
  · have hex_j : ∃ j₀ : Fin (k + 2), v j₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv0 (funext hall)
    obtain ⟨j₀, hvj⟩ := hex_j
    let M := alignNonzeroEquiv v j₀ hvj
    let ML : (E × ℝ) →ₗ[ℝ] (Model (k + 1) × ℝ) := M.toLinearMap.comp L
    let A : E →ₗ[ℝ] Model (k + 1) :=
      (LinearMap.fst ℝ (Model (k + 1)) ℝ).comp (ML.comp (LinearMap.inl ℝ E ℝ))
    have hML_fst : ∀ x : E, ∀ t : ℝ, (ML (x, t)).1 = A x := by
      intro x t
      have hdecomp : (x, t) = LinearMap.inl ℝ E ℝ x + t • ((0 : E), (1 : ℝ)) := by simp
      have hMv : ML (0, 1) = (0, 1) := alignNonzeroEquiv_apply_self v j₀ hvj
      rw [hdecomp, map_add, map_smul]
      change (ML (LinearMap.inl ℝ E ℝ x) + t • ML (0, 1)).1 = A x
      rw [hMv]; simp [A]
    have hW_ne : (interior (ML '' (S ×ˢ Set.univ))).Nonempty := by
      have hopen : IsOpen (M '' interior (L '' (S ×ˢ Set.univ))) :=
        M.toContinuousLinearEquiv.isOpenMap _ isOpen_interior
      have hsubM : M '' interior (L '' (S ×ˢ Set.univ)) ⊆ ML '' (S ×ˢ Set.univ) := by
        rintro _ ⟨w, hw, rfl⟩
        obtain ⟨z, hz, rfl⟩ := interior_subset hw
        exact ⟨z, hz, rfl⟩
      exact (hne.image M).mono (interior_maximal hsubM hopen)
    have hO_open : IsOpen (Prod.fst '' interior (ML '' (S ×ˢ Set.univ))) :=
      isOpen_fst_image isOpen_interior
    have hO_ne : (Prod.fst '' interior (ML '' (S ×ˢ Set.univ))).Nonempty :=
      hW_ne.image Prod.fst
    have hO_sub : Prod.fst '' interior (ML '' (S ×ˢ Set.univ)) ⊆ A '' S := by
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨⟨x, t⟩, ⟨hx, -⟩, rfl⟩ := interior_subset hw
      exact ⟨x, hx, (hML_fst x t).symm⟩
    have hSA : ShowsDim S (k + 1) := ⟨A, hO_ne.mono (interior_maximal hO_sub hO_open)⟩
    exact Nat.not_succ_le_self k (ShowsDim.le hSA)

theorem dimension_prod_univ_model_le :
    ∀ (m : ℕ) {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
      (S : Set E₀),
      dimension (S ×ˢ (Set.univ : Set (Model m))) ≤ dimension S + m
  | 0, E₀, _, _, _, S => by
      let σ : E₀ →ₗ[ℝ] E₀ × Model 0 := LinearMap.inl ℝ E₀ (Model 0)
      have heq : S ×ˢ (Set.univ : Set (Model 0)) = σ '' S := by
        ext ⟨x, u⟩
        have hu : u = 0 := Subsingleton.elim u 0
        subst hu
        simp [σ]
      rw [heq, Nat.add_zero]
      exact dimension_linear_image_le σ S
  | m + 1, E₀, _, _, _, S => by
      let j := joinCoord m
      let e : ((E₀ × Model m) × ℝ) ≃ₗ[ℝ] (E₀ × Model (m + 1)) :=
        { toFun := fun z => (z.1.1, j (z.1.2, z.2))
          map_add' := fun z₁ z₂ => by
            apply Prod.ext
            · rfl
            · change j ((z₁.1.2, z₁.2) + (z₂.1.2, z₂.2)) = j (z₁.1.2, z₁.2) + j (z₂.1.2, z₂.2)
              exact map_add j _ _
          map_smul' := fun c z => by
            apply Prod.ext
            · rfl
            · change j (c • (z.1.2, z.2)) = c • j (z.1.2, z.2)
              exact map_smul j c _
          invFun := fun w => ((w.1, (j.symm w.2).1), (j.symm w.2).2)
          left_inv := fun ⟨⟨x, u⟩, t⟩ => by simp
          right_inv := fun ⟨x, y⟩ => by simp }
      have himg : e '' ((S ×ˢ (Set.univ : Set (Model m))) ×ˢ (Set.univ : Set ℝ)) =
          S ×ˢ (Set.univ : Set (Model (m + 1))) := by
        ext ⟨x, y⟩
        simp only [Set.mem_image, Set.mem_prod, Set.mem_univ, and_true]
        constructor
        · rintro ⟨⟨⟨x', _⟩, _⟩, hx', heq⟩
          obtain ⟨rfl, _⟩ := Prod.mk.inj heq
          exact hx'
        · intro hx
          refine ⟨e.symm (x, y), hx, e.apply_symm_apply (x, y)⟩
      rw [← himg, dimension_linearEquiv e]
      calc dimension ((S ×ˢ (Set.univ : Set (Model m))) ×ˢ (Set.univ : Set ℝ))
          ≤ dimension (S ×ˢ (Set.univ : Set (Model m))) + 1 :=
            dimension_prod_univ_real_le _
        _ ≤ (dimension S + m) + 1 := Nat.add_le_add_right (dimension_prod_univ_model_le m S) 1
        _ = dimension S + (m + 1) := by omega

end SemiDimCalculus

end
end MultiplicationBudget.DropUnion
