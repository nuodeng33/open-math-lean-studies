module

public import DropUnion.CollarAndSurgery25
public import ReflectionB.Counts
public import ReflectionB.GenericParity

/-! DROP-FLAG §§3–5; DROP-B §§1–4; DROP-UNION §§1–3:
1. Semialgebraic dimension calculus built directly on `StructureCompetition.SemiGeometry`:
   - `showsDim_mono_dim`, `dimension_le_iff_not_showsDim_succ`, `dimension_union_le`,
     `dimension_iUnion_fintype_le`, `dimension_linear_image_le`, `dimension_closure_le`.
   - `dimension_subsingleton_fiber_le` and `dimension_unique_fiber_le`: any semialgebraic relation
     `Γ ⊆ E × F` over `S ⊆ E` with `{y | (x, y) ∈ Γ}.Subsingleton` satisfies
     `dimension Γ ≤ dimension S` (yielding `dimension_pmap_image_le` and Grassmannian Gram–Schmidt
     projector image bounds with zero determinants or square roots).
   - `dimension_prod_univ_real_le` and `dimension_prod_univ_model_le`:
     `dimension (S × ℝ^m) ≤ dimension S + m`.
2. Global 25-parameter polynomial normal-form basis `normPolyBasis25` / `normBasis25` covering
   `ActualSpacesA`, `ActualSpacesB`, `ActualSpacesC`, proving `dimension OmegaA ≤ 25`,
   `dimension OmegaB ≤ 25`, `dimension OmegaC ≤ 25`, `dimension OmegaUnion ≤ 25`, and preserving
   `dimension ≤ 24` on Grassmannian closures of proper subloci.
3. Grassmannian 8-coordinate pivot strata & output-cone dimension bound:
   for any semialgebraic `Sig ⊆ Gr8` with `dimension Sig ≤ 24`,
   `dimension (outputCone Sig) ≤ 32`, `interior (closure (outputCone Sig)) = ∅`, and there exists an
   algebraically independent target `p : E32` over `ℚ` with `0 < p₃₂` avoiding `closure (outputCone Sig)`
   (so `∀ P ∈ Sig, collarSection p P ≠ 0`).
4. Direct bridge from `ReflectionB.Fiber p` (`OrderedB.raw`) into `ActualSpacesB` zeros of
   `collarSection p`, with `Even (Nat.card (ReflectionB.Fiber p)) ↔ Even OrderedB.N`. -/
@[expose] public section
namespace MultiplicationBudget.DropUnion
open Filter Topology Set Metric Polynomial
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section

/-! ### Part I: Semialgebraic Dimension Calculus (`SemiGeometry`) -/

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

/-! ### Part II: Global 25-Parameter Normal-Form Family Covering `ActualSpacesA/B/C` -/

def normPolyBasis25 (s : Rank32.Shape) (u : Fin 25 → ℝ) : Fin 8 → ℝ[X] :=
  let a : ℝ[X] := X * X
  let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3
  let C8 : ℝ[X] := B * B + C (u 1) * (a * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3
  let D12 : ℝ[X] := (B + C (u 4) * X + C (u 5) * a) *
    (C8 + C (u 6) * X + C (u 7) * a + C (u 8) * B)
  match s with
  | .square16 =>
    let E16 : ℝ[X] := (B + C (u 9) * X + C (u 10) * a) *
      (D12 + C (u 11) * X + C (u 12) * a + C (u 13) * B + C (u 14) * C8)
    let F32 : ℝ[X] :=
      (E16 + C (u 15) * X + C (u 16) * a + C (u 17) * B + C (u 18) * C8 + C (u 19) * D12) *
      (E16 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
    fun idx => match idx.val with
      | 0 => 1 | 1 => X | 2 => a | 3 => B | 4 => C8 | 5 => D12 | 6 => E16 | _ => F32
  | .product20 =>
    let E20 : ℝ[X] := (C8 + C (u 9) * X + C (u 10) * a + C (u 11) * B) *
      (D12 + C (u 12) * X + C (u 13) * a + C (u 14) * B + C (u 15) * C8)
    let F32 : ℝ[X] := (D12 + C (u 16) * X + C (u 17) * a + C (u 18) * B + C (u 19) * C8) *
      (E20 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
    fun idx => match idx.val with
      | 0 => 1 | 1 => X | 2 => a | 3 => B | 4 => C8 | 5 => D12 | 6 => E20 | _ => F32
  | .product24 =>
    let E24 : ℝ[X] := (D12 + C (u 9) * X + C (u 10) * a + C (u 11) * B + C (u 12) * C8) *
      (D12 + C (u 13) * X + C (u 14) * a + C (u 15) * B + C (u 16) * C8)
    let F32 : ℝ[X] := (C8 + C (u 17) * X + C (u 18) * a + C (u 19) * B) *
      (E24 + C (u 20) * X + C (u 21) * a + C (u 22) * B + C (u 23) * C8 + C (u 24) * D12)
    fun idx => match idx.val with
      | 0 => 1 | 1 => X | 2 => a | 3 => B | 4 => C8 | 5 => D12 | 6 => E24 | _ => F32

def normBasis25 (s : Rank32.Shape) (u : Fin 25 → ℝ) (i : Fin 8) : E32 :=
  polyToE32 (normPolyBasis25 s u i)

def reparam35To25 (s : Rank32.Shape) (p : Fin 35 → ℝ) : Fin 25 → ℝ :=
  let u0 := p 0 + p 1
  let βa := p 0 * p 1
  let q3 := p 3 + βa
  let q5 := p 5 + βa
  let u1 := q3 + q5
  let u2 := p 2 + p 4
  let u3 := p 2 * q5 + q3 * p 4 - u0 * q3 * q5
  let γB := q3 * q5
  let γa := p 2 * p 4
  let u4 := p 6
  let u5 := p 7 + βa
  let u6 := p 8
  let u7 := p 9 + γa + p 10 * βa
  let u8 := p 10 + γB
  match s with
  | .square16 =>
    fun idx => match idx.val with
      | 0 => u0
      | 1 => u1
      | 2 => u2
      | 3 => u3
      | 4 => u4
      | 5 => u5
      | 6 => u6
      | 7 => u7
      | 8 => u8
      | 9 => p 11
      | 10 => p 12 + βa
      | 11 => p 13
      | 12 => p 14 + p 16 * γa + p 15 * βa
      | 13 => p 15 + p 16 * γB
      | 14 => p 16
      | 15 => p 17
      | 16 => p 18 + p 20 * γa + p 19 * βa
      | 17 => p 19 + p 20 * γB
      | 18 => p 20
      | 19 => p 21
      | 20 => p 22
      | 21 => p 23 + p 25 * γa + p 24 * βa
      | 22 => p 24 + p 25 * γB
      | 23 => p 25
      | _ => p 26
  | .product20 =>
    fun idx => match idx.val with
      | 0 => u0
      | 1 => u1
      | 2 => u2
      | 3 => u3
      | 4 => u4
      | 5 => u5
      | 6 => u6
      | 7 => u7
      | 8 => u8
      | 9 => p 11
      | 10 => p 12 + γa + p 13 * βa
      | 11 => p 13 + γB
      | 12 => p 14
      | 13 => p 15 + p 17 * γa + p 16 * βa
      | 14 => p 16 + p 17 * γB
      | 15 => p 17
      | 16 => p 18
      | 17 => p 19 + p 21 * γa + p 20 * βa
      | 18 => p 20 + p 21 * γB
      | 19 => p 21
      | 20 => p 22
      | 21 => p 23 + p 25 * γa + p 24 * βa
      | 22 => p 24 + p 25 * γB
      | 23 => p 25
      | _ => p 26
  | .product24 =>
    fun idx => match idx.val with
      | 0 => u0
      | 1 => u1
      | 2 => u2
      | 3 => u3
      | 4 => u4
      | 5 => u5
      | 6 => u6
      | 7 => u7
      | 8 => u8
      | 9 => p 11
      | 10 => p 12 + p 14 * γa + p 13 * βa
      | 11 => p 13 + p 14 * γB
      | 12 => p 14
      | 13 => p 15
      | 14 => p 16 + p 18 * γa + p 17 * βa
      | 15 => p 17 + p 18 * γB
      | 16 => p 18
      | 17 => p 19
      | 18 => p 20 + γa + p 21 * βa
      | 19 => p 21 + γB
      | 20 => p 22
      | 21 => p 23 + p 25 * γa + p 24 * βa
      | 22 => p 24 + p 25 * γB
      | 23 => p 25
      | _ => p 26

theorem span_wirePolyBasis35_eq_normPolyBasis25 (s : Rank32.Shape) (p : Fin 35 → ℝ) :
    Submodule.span ℝ (Set.range (wirePolyBasis35 s p)) =
      Submodule.span ℝ (Set.range (normPolyBasis25 s (reparam35To25 s p))) := by
  let u := reparam35To25 s p
  let W := wirePolyBasis35 s p
  let N := normPolyBasis25 s u
  let βa := p 0 * p 1
  let q3 := p 3 + βa
  let q5 := p 5 + βa
  let γB := q3 * q5
  let γa := p 2 * p 4
  have h0 : W 0 = N 0 := by cases s <;> rfl
  have h1 : W 1 = N 1 := by cases s <;> rfl
  have h2 : W 2 = N 2 := by cases s <;> rfl
  have hu0 : u 0 = p 0 + p 1 := by cases s <;> rfl
  have hu1 : u 1 = q3 + q5 := by cases s <;> rfl
  have hu2 : u 2 = p 2 + p 4 := by cases s <;> rfl
  have hu3 : u 3 = p 2 * q5 + q3 * p 4 - (p 0 + p 1) * q3 * q5 := by cases s <;> rfl
  have h3 : W 3 = N 3 + βa • N 2 := by
    have hW3 : W 3 = (X * X + C (p 0) * X) * (X * X + C (p 1) * X) := by cases s <;> rfl
    have hN3 : N 3 = X ^ 4 + C (u 0) * X ^ 3 := by cases s <;> rfl
    have hN2 : N 2 = X * X := by cases s <;> rfl
    rw [hW3, hN3, hN2, hu0, Polynomial.smul_eq_C_mul]
    dsimp only [βa]
    simp only [map_add, map_mul]
    ring
  have h4 : W 4 = N 4 + γB • N 3 + γa • N 2 := by
    have hW4 : W 4 = (W 3 + C (p 2) * X + C (p 3) * (X * X)) *
        (W 3 + C (p 4) * X + C (p 5) * (X * X)) := by cases s <;> rfl
    have hN4 : N 4 = N 3 * N 3 + C (u 1) * ((X * X) * N 3) + C (u 2) * (X * N 3) + C (u 3) * X ^ 3 := by
      cases s <;> rfl
    have hN3 : N 3 = X ^ 4 + C (u 0) * X ^ 3 := by cases s <;> rfl
    have hN2 : N 2 = X * X := by cases s <;> rfl
    rw [hW4, h3, hN4, hN3, hN2, hu0, hu1, hu2, hu3,
      Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul]
    dsimp only [βa, q3, q5, γB, γa]
    simp only [map_add, map_sub, map_mul]
    ring
  have hlin2 : ∀ cX ca : ℝ,
      W 3 + C cX * X + C ca * N 2 = N 3 + C cX * X + C (ca + βa) * N 2 := by
    intro cX ca; rw [h3, Polynomial.smul_eq_C_mul]; simp only [map_add]; ring
  have hlin3 : ∀ cX ca cb : ℝ,
      W 4 + C cX * X + C ca * N 2 + C cb * W 3 =
        N 4 + C cX * X + C (ca + γa + cb * βa) * N 2 + C (cb + γB) * N 3 := by
    intro cX ca cb; rw [h4, h3]
    simp only [Polynomial.smul_eq_C_mul, map_add, map_mul]; ring
  have hlin4 : ∀ (D : ℝ[X]) (cX ca cb cc : ℝ),
      D + C cX * X + C ca * N 2 + C cb * W 3 + C cc * W 4 =
        D + C cX * X + C (ca + cc * γa + cb * βa) * N 2 + C (cb + cc * γB) * N 3 + C cc * N 4 := by
    intro D cX ca cb cc; rw [h4, h3]
    simp only [Polynomial.smul_eq_C_mul, map_add, map_mul]; ring
  have hlin5 : ∀ (E D : ℝ[X]) (cX ca cb cc cd : ℝ),
      E + C cX * X + C ca * N 2 + C cb * W 3 + C cc * W 4 + C cd * D =
        E + C cX * X + C (ca + cc * γa + cb * βa) * N 2 + C (cb + cc * γB) * N 3 + C cc * N 4 + C cd * D := by
    intro E D cX ca cb cc cd; rw [h4, h3]
    simp only [Polynomial.smul_eq_C_mul, map_add, map_mul]; ring
  have hN2 : N 2 = X * X := by cases s <;> rfl
  have h5 : W 5 = N 5 := by
    have hW5 : W 5 = (W 3 + C (p 6) * X + C (p 7) * N 2) *
        (W 4 + C (p 8) * X + C (p 9) * N 2 + C (p 10) * W 3) := by cases s <;> rfl
    have hN5 : N 5 = (N 3 + C (p 6) * X + C (p 7 + βa) * N 2) *
        (N 4 + C (p 8) * X + C (p 9 + γa + p 10 * βa) * N 2 + C (p 10 + γB) * N 3) := by
      cases s <;> rfl
    rw [hW5, hN5]
    exact congrArg₂ (· * ·) (hlin2 (p 6) (p 7)) (hlin3 (p 8) (p 9) (p 10))
  have h6 : W 6 = N 6 := by
    cases s with
    | square16 =>
      have hW6 : W 6 = (W 3 + C (p 11) * X + C (p 12) * N 2) *
          (W 5 + C (p 13) * X + C (p 14) * N 2 + C (p 15) * W 3 + C (p 16) * W 4) := rfl
      have hN6 : N 6 = (N 3 + C (p 11) * X + C (p 12 + βa) * N 2) *
          (N 5 + C (p 13) * X + C (p 14 + p 16 * γa + p 15 * βa) * N 2 + C (p 15 + p 16 * γB) * N 3 + C (p 16) * N 4) := rfl
      rw [hW6, h5, hN6]
      exact congrArg₂ (· * ·) (hlin2 _ _) (hlin4 _ _ _ _ _)
    | product20 =>
      have hW6 : W 6 = (W 4 + C (p 11) * X + C (p 12) * N 2 + C (p 13) * W 3) *
          (W 5 + C (p 14) * X + C (p 15) * N 2 + C (p 16) * W 3 + C (p 17) * W 4) := rfl
      have hN6 : N 6 = (N 4 + C (p 11) * X + C (p 12 + γa + p 13 * βa) * N 2 + C (p 13 + γB) * N 3) *
          (N 5 + C (p 14) * X + C (p 15 + p 17 * γa + p 16 * βa) * N 2 + C (p 16 + p 17 * γB) * N 3 + C (p 17) * N 4) := rfl
      rw [hW6, h5, hN6]
      exact congrArg₂ (· * ·) (hlin3 _ _ _) (hlin4 _ _ _ _ _)
    | product24 =>
      have hW6 : W 6 = (W 5 + C (p 11) * X + C (p 12) * N 2 + C (p 13) * W 3 + C (p 14) * W 4) *
          (W 5 + C (p 15) * X + C (p 16) * N 2 + C (p 17) * W 3 + C (p 18) * W 4) := rfl
      have hN6 : N 6 = (N 5 + C (p 11) * X + C (p 12 + p 14 * γa + p 13 * βa) * N 2 + C (p 13 + p 14 * γB) * N 3 + C (p 14) * N 4) *
          (N 5 + C (p 15) * X + C (p 16 + p 18 * γa + p 17 * βa) * N 2 + C (p 17 + p 18 * γB) * N 3 + C (p 18) * N 4) := rfl
      rw [hW6, h5, hN6]
      exact congrArg₂ (· * ·) (hlin4 _ _ _ _ _) (hlin4 _ _ _ _ _)
  have h7 : W 7 = N 7 := by
    cases s with
    | square16 =>
      have hW7 : W 7 = (W 6 + C (p 17) * X + C (p 18) * N 2 + C (p 19) * W 3 + C (p 20) * W 4 + C (p 21) * W 5) *
          (W 6 + C (p 22) * X + C (p 23) * N 2 + C (p 24) * W 3 + C (p 25) * W 4 + C (p 26) * W 5) := rfl
      have hN7 : N 7 = (N 6 + C (p 17) * X + C (p 18 + p 20 * γa + p 19 * βa) * N 2 + C (p 19 + p 20 * γB) * N 3 + C (p 20) * N 4 + C (p 21) * N 5) *
          (N 6 + C (p 22) * X + C (p 23 + p 25 * γa + p 24 * βa) * N 2 + C (p 24 + p 25 * γB) * N 3 + C (p 25) * N 4 + C (p 26) * N 5) := rfl
      rw [hW7, h6, h5, hN7]
      exact congrArg₂ (· * ·) (hlin5 _ _ _ _ _ _ _) (hlin5 _ _ _ _ _ _ _)
    | product20 =>
      have hW7 : W 7 = (W 5 + C (p 18) * X + C (p 19) * N 2 + C (p 20) * W 3 + C (p 21) * W 4) *
          (W 6 + C (p 22) * X + C (p 23) * N 2 + C (p 24) * W 3 + C (p 25) * W 4 + C (p 26) * W 5) := rfl
      have hN7 : N 7 = (N 5 + C (p 18) * X + C (p 19 + p 21 * γa + p 20 * βa) * N 2 + C (p 20 + p 21 * γB) * N 3 + C (p 21) * N 4) *
          (N 6 + C (p 22) * X + C (p 23 + p 25 * γa + p 24 * βa) * N 2 + C (p 24 + p 25 * γB) * N 3 + C (p 25) * N 4 + C (p 26) * N 5) := rfl
      rw [hW7, h6, h5, hN7]
      exact congrArg₂ (· * ·) (hlin4 _ _ _ _ _) (hlin5 _ _ _ _ _ _ _)
    | product24 =>
      have hW7 : W 7 = (W 4 + C (p 19) * X + C (p 20) * N 2 + C (p 21) * W 3) *
          (W 6 + C (p 22) * X + C (p 23) * N 2 + C (p 24) * W 3 + C (p 25) * W 4 + C (p 26) * W 5) := rfl
      have hN7 : N 7 = (N 4 + C (p 19) * X + C (p 20 + γa + p 21 * βa) * N 2 + C (p 21 + γB) * N 3) *
          (N 6 + C (p 22) * X + C (p 23 + p 25 * γa + p 24 * βa) * N 2 + C (p 24 + p 25 * γB) * N 3 + C (p 25) * N 4 + C (p 26) * N 5) := rfl
      rw [hW7, h6, h5, hN7]
      exact congrArg₂ (· * ·) (hlin3 _ _ _) (hlin5 _ _ _ _ _ _ _)
  have hmemN : ∀ i : Fin 8, N i ∈ Submodule.span ℝ (Set.range N) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  have hmemW : ∀ i : Fin 8, W i ∈ Submodule.span ℝ (Set.range W) :=
    fun i => Submodule.subset_span ⟨i, rfl⟩
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    interval_cases v
    · change W 0 ∈ _; rw [h0]; exact hmemN 0
    · change W 1 ∈ _; rw [h1]; exact hmemN 1
    · change W 2 ∈ _; rw [h2]; exact hmemN 2
    · change W 3 ∈ _; rw [h3]; exact Submodule.add_mem _ (hmemN 3) (Submodule.smul_mem _ _ (hmemN 2))
    · change W 4 ∈ _; rw [h4]; exact Submodule.add_mem _ (Submodule.add_mem _ (hmemN 4)
        (Submodule.smul_mem _ _ (hmemN 3))) (Submodule.smul_mem _ _ (hmemN 2))
    · change W 5 ∈ _; rw [h5]; exact hmemN 5
    · change W 6 ∈ _; rw [h6]; exact hmemN 6
    · change W 7 ∈ _; rw [h7]; exact hmemN 7
  · rw [Submodule.span_le]
    rintro _ ⟨⟨v, hv⟩, rfl⟩
    have hN3W : N 3 ∈ Submodule.span ℝ (Set.range W) := by
      have heq : N 3 = W 3 - βa • W 2 := by rw [h3, h2]; abel
      rw [heq]; exact Submodule.sub_mem _ (hmemW 3) (Submodule.smul_mem _ _ (hmemW 2))
    have hN4W : N 4 ∈ Submodule.span ℝ (Set.range W) := by
      have heq : N 4 = W 4 - γB • N 3 - γa • W 2 := by rw [h4, h2]; abel
      rw [heq]; exact Submodule.sub_mem _ (Submodule.sub_mem _ (hmemW 4)
        (Submodule.smul_mem _ _ hN3W)) (Submodule.smul_mem _ _ (hmemW 2))
    interval_cases v
    · change N 0 ∈ _; rw [← h0]; exact hmemW 0
    · change N 1 ∈ _; rw [← h1]; exact hmemW 1
    · change N 2 ∈ _; rw [← h2]; exact hmemW 2
    · change N 3 ∈ _; exact hN3W
    · change N 4 ∈ _; exact hN4W
    · change N 5 ∈ _; rw [← h5]; exact hmemW 5
    · change N 6 ∈ _; rw [← h6]; exact hmemW 6
    · change N 7 ∈ _; rw [← h7]; exact hmemW 7

lemma isPolyRows_normPolyBasis25 (s : Rank32.Shape) (i : Fin 8) :
    IsPolyRows (fun u : Fin 25 → ℝ => normPolyBasis25 s u i) := by
  have h1 : IsPolyRows (fun _ : Fin 25 → ℝ => (1 : ℝ[X])) := isPolyRows_const 1
  have hX : IsPolyRows (fun _ : Fin 25 → ℝ => (X : ℝ[X])) := isPolyRows_const X
  have hX3 : IsPolyRows (fun _ : Fin 25 → ℝ => (X ^ 3 : ℝ[X])) := isPolyRows_const (X ^ 3)
  have hX4 : IsPolyRows (fun _ : Fin 25 → ℝ => (X ^ 4 : ℝ[X])) := isPolyRows_const (X ^ 4)
  have ha : IsPolyRows (fun _ : Fin 25 → ℝ => (X * X : ℝ[X])) := isPolyRows_mul hX hX
  have hc : ∀ k : Fin 25, IsPolyRows (fun u : Fin 25 → ℝ => C (u k)) :=
    fun k => isPolyRows_C (isPoly_coord k)
  have hB : IsPolyRows (fun u : Fin 25 → ℝ => X ^ 4 + C (u 0) * X ^ 3) :=
    isPolyRows_add hX4 (isPolyRows_mul (hc 0) hX3)
  let BF := fun u : Fin 25 → ℝ => X ^ 4 + C (u 0) * X ^ 3
  have hC8 : IsPolyRows (fun u : Fin 25 → ℝ =>
      BF u * BF u + C (u 1) * ((X * X) * BF u) + C (u 2) * (X * BF u) + C (u 3) * X ^ 3) :=
    isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_mul hB hB)
      (isPolyRows_mul (hc 1) (isPolyRows_mul ha hB)))
      (isPolyRows_mul (hc 2) (isPolyRows_mul hX hB)))
      (isPolyRows_mul (hc 3) hX3)
  let CF := fun u : Fin 25 → ℝ =>
    BF u * BF u + C (u 1) * ((X * X) * BF u) + C (u 2) * (X * BF u) + C (u 3) * X ^ 3
  have hD12 : IsPolyRows (fun u : Fin 25 → ℝ =>
      (BF u + C (u 4) * X + C (u 5) * (X * X)) *
      (CF u + C (u 6) * X + C (u 7) * (X * X) + C (u 8) * BF u)) :=
    isPolyRows_mul
      (isPolyRows_add (isPolyRows_add hB (isPolyRows_mul (hc 4) hX)) (isPolyRows_mul (hc 5) ha))
      (isPolyRows_add (isPolyRows_add (isPolyRows_add hC8 (isPolyRows_mul (hc 6) hX))
        (isPolyRows_mul (hc 7) ha)) (isPolyRows_mul (hc 8) hB))
  fin_cases i
  · cases s <;> exact h1
  · cases s <;> exact hX
  · cases s <;> exact ha
  · cases s <;> exact hB
  · cases s <;> exact hC8
  · cases s <;> exact hD12
  · cases s with
    | square16 =>
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add hB (isPolyRows_mul (hc 9) hX)) (isPolyRows_mul (hc 10) ha))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hD12 (isPolyRows_mul (hc 11) hX))
          (isPolyRows_mul (hc 12) ha)) (isPolyRows_mul (hc 13) hB)) (isPolyRows_mul (hc 14) hC8))
    | product20 =>
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add hC8 (isPolyRows_mul (hc 9) hX))
          (isPolyRows_mul (hc 10) ha)) (isPolyRows_mul (hc 11) hB))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hD12 (isPolyRows_mul (hc 12) hX))
          (isPolyRows_mul (hc 13) ha)) (isPolyRows_mul (hc 14) hB)) (isPolyRows_mul (hc 15) hC8))
    | product24 =>
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hD12 (isPolyRows_mul (hc 9) hX))
          (isPolyRows_mul (hc 10) ha)) (isPolyRows_mul (hc 11) hB)) (isPolyRows_mul (hc 12) hC8))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hD12 (isPolyRows_mul (hc 13) hX))
          (isPolyRows_mul (hc 14) ha)) (isPolyRows_mul (hc 15) hB)) (isPolyRows_mul (hc 16) hC8))
  · cases s with
    | square16 =>
      have hE16 := isPolyRows_mul
        (isPolyRows_add (isPolyRows_add hB (isPolyRows_mul (hc 9) hX)) (isPolyRows_mul (hc 10) ha))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hD12 (isPolyRows_mul (hc 11) hX))
          (isPolyRows_mul (hc 12) ha)) (isPolyRows_mul (hc 13) hB)) (isPolyRows_mul (hc 14) hC8))
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hE16
          (isPolyRows_mul (hc 15) hX)) (isPolyRows_mul (hc 16) ha))
          (isPolyRows_mul (hc 17) hB)) (isPolyRows_mul (hc 18) hC8)) (isPolyRows_mul (hc 19) hD12))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hE16
          (isPolyRows_mul (hc 20) hX)) (isPolyRows_mul (hc 21) ha))
          (isPolyRows_mul (hc 22) hB)) (isPolyRows_mul (hc 23) hC8)) (isPolyRows_mul (hc 24) hD12))
    | product20 =>
      have hE20 := isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add hC8 (isPolyRows_mul (hc 9) hX))
          (isPolyRows_mul (hc 10) ha)) (isPolyRows_mul (hc 11) hB))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hD12 (isPolyRows_mul (hc 12) hX))
          (isPolyRows_mul (hc 13) ha)) (isPolyRows_mul (hc 14) hB)) (isPolyRows_mul (hc 15) hC8))
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hD12 (isPolyRows_mul (hc 16) hX))
          (isPolyRows_mul (hc 17) ha)) (isPolyRows_mul (hc 18) hB)) (isPolyRows_mul (hc 19) hC8))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hE20
          (isPolyRows_mul (hc 20) hX)) (isPolyRows_mul (hc 21) ha))
          (isPolyRows_mul (hc 22) hB)) (isPolyRows_mul (hc 23) hC8)) (isPolyRows_mul (hc 24) hD12))
    | product24 =>
      have hE24 := isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hD12 (isPolyRows_mul (hc 9) hX))
          (isPolyRows_mul (hc 10) ha)) (isPolyRows_mul (hc 11) hB)) (isPolyRows_mul (hc 12) hC8))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hD12 (isPolyRows_mul (hc 13) hX))
          (isPolyRows_mul (hc 14) ha)) (isPolyRows_mul (hc 15) hB)) (isPolyRows_mul (hc 16) hC8))
      exact isPolyRows_mul
        (isPolyRows_add (isPolyRows_add (isPolyRows_add hC8 (isPolyRows_mul (hc 17) hX))
          (isPolyRows_mul (hc 18) ha)) (isPolyRows_mul (hc 19) hB))
        (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add (isPolyRows_add hE24
          (isPolyRows_mul (hc 20) hX)) (isPolyRows_mul (hc 21) ha))
          (isPolyRows_mul (hc 22) hB)) (isPolyRows_mul (hc 23) hC8)) (isPolyRows_mul (hc 24) hD12))

lemma pmap_normBasis25 (s : Rank32.Shape) : PMap (normBasis25 s) :=
  pmap_pi fun i => pmap_polyToE32_of_isPolyRows (isPolyRows_normPolyBasis25 s i)

lemma normPolyBasis25_triangular (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    ∀ i : Fin 8, HasCap (wirePivotDeg s i) (normPolyBasis25 s u i) ∧
      (normPolyBasis25 s u i).coeff (wirePivotDeg s i) = 1 := by
  have ha : HasCap 2 (X * X : ℝ[X]) ∧ (X * X : ℝ[X]).coeff 2 = 1 := by
    have hX2 : (X * X : ℝ[X]) = X ^ 2 := (sq X).symm
    rw [hX2]; exact ⟨hasCap_X_pow 2, by simp⟩
  let B : ℝ[X] := X ^ 4 + C (u 0) * X ^ 3
  have hB_cap : HasCap 4 B :=
    hasCap_add (hasCap_X_pow 4) (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 3)))
  have hB_top : B.coeff 4 = 1 := by
    dsimp [B]; simp [coeff_X_pow]
  let C8 : ℝ[X] := B * B + C (u 1) * ((X * X) * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3
  have hC8_low : HasCap 6 (C (u 1) * ((X * X) * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3) :=
    hasCap_add (hasCap_add (hasCap_C_mul _ (hasCap_mul ha.1 hB_cap))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_mul hasCap_X hB_cap))))
      (hasCap_mono (by decide) (hasCap_C_mul _ (hasCap_X_pow 3)))
  have hsp : C8 = B * B + (C (u 1) * ((X * X) * B) + C (u 2) * (X * B) + C (u 3) * X ^ 3) := by
    dsimp [C8]; ring
  have hC8_cap : HasCap 8 C8 := by
    rw [hsp]
    exact hasCap_add (hasCap_mul hB_cap hB_cap) (hasCap_mono (by decide) hC8_low)
  have hC8_top : C8.coeff 8 = 1 := by
    rw [hsp, coeff_add, hC8_low 8 (by decide), add_zero]
    change (B * B).coeff (4 + 4) = 1
    rw [coeff_top_mul hB_cap hB_cap, hB_top, mul_one]
  have hprod_monic : ∀ {d1 d2 : ℕ} {P1 L1 P2 L2 : ℝ[X]},
      HasCap d1 P1 → P1.coeff d1 = 1 → HasCap (d1 - 1) L1 → 1 ≤ d1 →
      HasCap d2 P2 → P2.coeff d2 = 1 → HasCap (d2 - 1) L2 → 1 ≤ d2 →
      HasCap (d1 + d2) ((P1 + L1) * (P2 + L2)) ∧ ((P1 + L1) * (P2 + L2)).coeff (d1 + d2) = 1 := by
    intro d1 d2 P1 L1 P2 L2 hc1 ht1 hl1 hd1 hc2 ht2 hl2 hd2
    have h1 : HasCap d1 (P1 + L1) := hasCap_add hc1 (hasCap_mono (by omega) hl1)
    have h2 : HasCap d2 (P2 + L2) := hasCap_add hc2 (hasCap_mono (by omega) hl2)
    have ht1' : (P1 + L1).coeff d1 = 1 := by rw [coeff_add, ht1, hl1 d1 (by omega), add_zero]
    have ht2' : (P2 + L2).coeff d2 = 1 := by rw [coeff_add, ht2, hl2 d2 (by omega), add_zero]
    exact ⟨hasCap_mul h1 h2, by rw [coeff_top_mul h1 h2, ht1', ht2', mul_one]⟩
  let L_B (c1 c2 : ℝ) : ℝ[X] := C c1 * X + C c2 * (X * X)
  have hLB : ∀ c1 c2, HasCap 3 (L_B c1 c2) := fun c1 c2 =>
    hasCap_add (hasCap_mono (by decide) (hasCap_C_mul _ hasCap_X))
      (hasCap_mono (by decide) (hasCap_C_mul _ ha.1))
  let L_C (c1 c2 c3 : ℝ) : ℝ[X] := C c1 * X + C c2 * (X * X) + C c3 * B
  have hLC : ∀ c1 c2 c3, HasCap 7 (L_C c1 c2 c3) := fun c1 c2 c3 =>
    hasCap_add (hasCap_mono (by decide) (hLB c1 c2))
      (hasCap_mono (by decide) (hasCap_C_mul _ hB_cap))
  let D12 : ℝ[X] := (B + L_B (u 4) (u 5)) * (C8 + L_C (u 6) (u 7) (u 8))
  have hD12 := hprod_monic hB_cap hB_top (hLB (u 4) (u 5)) (by decide)
    hC8_cap hC8_top (hLC (u 6) (u 7) (u 8)) (by decide)
  let L_D (c1 c2 c3 c4 : ℝ) : ℝ[X] := L_C c1 c2 c3 + C c4 * C8
  have hLD : ∀ c1 c2 c3 c4, HasCap 11 (L_D c1 c2 c3 c4) := fun c1 c2 c3 c4 =>
    hasCap_add (hasCap_mono (by decide) (hLC c1 c2 c3))
      (hasCap_mono (by decide) (hasCap_C_mul _ hC8_cap))
  rintro ⟨v, hv⟩
  interval_cases v
  · change HasCap (wirePivotDeg s ⟨0, by decide⟩) (normPolyBasis25 s u ⟨0, by decide⟩) ∧
      (normPolyBasis25 s u ⟨0, by decide⟩).coeff (wirePivotDeg s ⟨0, by decide⟩) = 1
    cases s <;> exact ⟨hasCap_one, by simp [wirePivotDeg, normPolyBasis25]⟩
  · change HasCap (wirePivotDeg s ⟨1, by decide⟩) (normPolyBasis25 s u ⟨1, by decide⟩) ∧
      (normPolyBasis25 s u ⟨1, by decide⟩).coeff (wirePivotDeg s ⟨1, by decide⟩) = 1
    cases s <;> exact ⟨hasCap_X, by simp [wirePivotDeg, normPolyBasis25]⟩
  · change HasCap (wirePivotDeg s ⟨2, by decide⟩) (normPolyBasis25 s u ⟨2, by decide⟩) ∧
      (normPolyBasis25 s u ⟨2, by decide⟩).coeff (wirePivotDeg s ⟨2, by decide⟩) = 1
    cases s <;> exact ha
  · change HasCap (wirePivotDeg s ⟨3, by decide⟩) (normPolyBasis25 s u ⟨3, by decide⟩) ∧
      (normPolyBasis25 s u ⟨3, by decide⟩).coeff (wirePivotDeg s ⟨3, by decide⟩) = 1
    cases s <;> exact ⟨hB_cap, hB_top⟩
  · change HasCap (wirePivotDeg s ⟨4, by decide⟩) (normPolyBasis25 s u ⟨4, by decide⟩) ∧
      (normPolyBasis25 s u ⟨4, by decide⟩).coeff (wirePivotDeg s ⟨4, by decide⟩) = 1
    cases s <;> exact ⟨hC8_cap, hC8_top⟩
  · change HasCap (wirePivotDeg s ⟨5, by decide⟩) (normPolyBasis25 s u ⟨5, by decide⟩) ∧
      (normPolyBasis25 s u ⟨5, by decide⟩).coeff (wirePivotDeg s ⟨5, by decide⟩) = 1
    have heq : normPolyBasis25 s u ⟨5, by decide⟩ = D12 := by
      cases s <;> (dsimp only [normPolyBasis25, D12, C8, B, L_B, L_C]; simp only [add_assoc])
    rw [heq]
    cases s <;> exact hD12
  · change HasCap (wirePivotDeg s ⟨6, by decide⟩) (normPolyBasis25 s u ⟨6, by decide⟩) ∧
      (normPolyBasis25 s u ⟨6, by decide⟩).coeff (wirePivotDeg s ⟨6, by decide⟩) = 1
    cases s with
    | square16 =>
      have hE := hprod_monic hB_cap hB_top (hLB (u 9) (u 10)) (by decide)
        hD12.1 hD12.2 (hLD (u 11) (u 12) (u 13) (u 14)) (by decide)
      have heq : normPolyBasis25 .square16 u ⟨6, by decide⟩ =
          (B + L_B (u 9) (u 10)) * (D12 + L_D (u 11) (u 12) (u 13) (u 14)) := by
        dsimp only [normPolyBasis25, D12, C8, B, L_B, L_C, L_D]
        simp only [add_assoc]
      rw [heq]; exact hE
    | product20 =>
      have hE := hprod_monic hC8_cap hC8_top (hLC (u 9) (u 10) (u 11)) (by decide)
        hD12.1 hD12.2 (hLD (u 12) (u 13) (u 14) (u 15)) (by decide)
      have heq : normPolyBasis25 .product20 u ⟨6, by decide⟩ =
          (C8 + L_C (u 9) (u 10) (u 11)) * (D12 + L_D (u 12) (u 13) (u 14) (u 15)) := by
        dsimp only [normPolyBasis25, D12, C8, B, L_B, L_C, L_D]
        simp only [add_assoc]
      rw [heq]; exact hE
    | product24 =>
      have hE := hprod_monic hD12.1 hD12.2 (hLD (u 9) (u 10) (u 11) (u 12)) (by decide)
        hD12.1 hD12.2 (hLD (u 13) (u 14) (u 15) (u 16)) (by decide)
      have heq : normPolyBasis25 .product24 u ⟨6, by decide⟩ =
          (D12 + L_D (u 9) (u 10) (u 11) (u 12)) * (D12 + L_D (u 13) (u 14) (u 15) (u 16)) := by
        dsimp only [normPolyBasis25, D12, C8, B, L_B, L_C, L_D]
        simp only [add_assoc]
      rw [heq]; exact hE
  · change HasCap (wirePivotDeg s ⟨7, by decide⟩) (normPolyBasis25 s u ⟨7, by decide⟩) ∧
      (normPolyBasis25 s u ⟨7, by decide⟩).coeff (wirePivotDeg s ⟨7, by decide⟩) = 1
    cases s with
    | square16 =>
      let E16 := (B + L_B (u 9) (u 10)) * (D12 + L_D (u 11) (u 12) (u 13) (u 14))
      have hE := hprod_monic hB_cap hB_top (hLB (u 9) (u 10)) (by decide)
        hD12.1 hD12.2 (hLD (u 11) (u 12) (u 13) (u 14)) (by decide)
      have hLE1 : HasCap 15 (L_D (u 15) (u 16) (u 17) (u 18) + C (u 19) * D12) :=
        hasCap_add (hasCap_mono (by decide) (hLD _ _ _ _))
          (hasCap_mono (by decide) (hasCap_C_mul _ hD12.1))
      have hLE2 : HasCap 15 (L_D (u 20) (u 21) (u 22) (u 23) + C (u 24) * D12) :=
        hasCap_add (hasCap_mono (by decide) (hLD _ _ _ _))
          (hasCap_mono (by decide) (hasCap_C_mul _ hD12.1))
      have hF := hprod_monic hE.1 hE.2 hLE1 (by decide) hE.1 hE.2 hLE2 (by decide)
      have heq : normPolyBasis25 .square16 u ⟨7, by decide⟩ =
          (E16 + (L_D (u 15) (u 16) (u 17) (u 18) + C (u 19) * D12)) *
          (E16 + (L_D (u 20) (u 21) (u 22) (u 23) + C (u 24) * D12)) := by
        dsimp only [normPolyBasis25, E16, D12, C8, B, L_B, L_C, L_D]
        simp only [add_assoc]
      rw [heq]; exact hF
    | product20 =>
      let E20 := (C8 + L_C (u 9) (u 10) (u 11)) * (D12 + L_D (u 12) (u 13) (u 14) (u 15))
      have hE := hprod_monic hC8_cap hC8_top (hLC (u 9) (u 10) (u 11)) (by decide)
        hD12.1 hD12.2 (hLD (u 12) (u 13) (u 14) (u 15)) (by decide)
      have hLE : HasCap 19 (L_D (u 20) (u 21) (u 22) (u 23) + C (u 24) * D12) :=
        hasCap_add (hasCap_mono (by decide) (hLD _ _ _ _))
          (hasCap_mono (by decide) (hasCap_C_mul _ hD12.1))
      have hF := hprod_monic hD12.1 hD12.2 (hLD (u 16) (u 17) (u 18) (u 19)) (by decide)
        hE.1 hE.2 hLE (by decide)
      have heq : normPolyBasis25 .product20 u ⟨7, by decide⟩ =
          (D12 + L_D (u 16) (u 17) (u 18) (u 19)) *
          (E20 + (L_D (u 20) (u 21) (u 22) (u 23) + C (u 24) * D12)) := by
        dsimp only [normPolyBasis25, E20, D12, C8, B, L_B, L_C, L_D]
        simp only [add_assoc]
      rw [heq]; exact hF
    | product24 =>
      let E24 := (D12 + L_D (u 9) (u 10) (u 11) (u 12)) * (D12 + L_D (u 13) (u 14) (u 15) (u 16))
      have hE := hprod_monic hD12.1 hD12.2 (hLD (u 9) (u 10) (u 11) (u 12)) (by decide)
        hD12.1 hD12.2 (hLD (u 13) (u 14) (u 15) (u 16)) (by decide)
      have hLE : HasCap 23 (L_D (u 20) (u 21) (u 22) (u 23) + C (u 24) * D12) :=
        hasCap_add (hasCap_mono (by decide) (hLD _ _ _ _))
          (hasCap_mono (by decide) (hasCap_C_mul _ hD12.1))
      have hF := hprod_monic hC8_cap hC8_top (hLC (u 17) (u 18) (u 19)) (by decide)
        hE.1 hE.2 hLE (by decide)
      have heq : normPolyBasis25 .product24 u ⟨7, by decide⟩ =
          (C8 + L_C (u 17) (u 18) (u 19)) *
          (E24 + (L_D (u 20) (u 21) (u 22) (u 23) + C (u 24) * D12)) := by
        dsimp only [normPolyBasis25, E24, D12, C8, B, L_B, L_C, L_D]
        simp only [add_assoc]
      rw [heq]; exact hF

theorem linearIndependent_normBasis25 (s : Rank32.Shape) (u : Fin 25 → ℝ) :
    LinearIndependent ℝ (normBasis25 s u) := by
  obtain ⟨hmono, hle32, _⟩ := wirePolyBasis35_triangular s 0
  have htri := normPolyBasis25_triangular s u
  rw [Fintype.linearIndependent_iff]
  intro c hc
  suffices hall : ∀ m : ℕ, m < 8 → ∀ idx : Fin 8, 7 - m ≤ idx.val → c idx = 0 by
    intro i; exact hall 7 (by decide) i (by omega)
  intro m
  induction m with
  | zero =>
    intro _ idx hidx
    have h7 : idx = 7 := Fin.ext (by omega)
    subst h7
    let d7 : Fin 33 := ⟨wirePivotDeg s 7, Nat.lt_succ_of_le (hle32 7)⟩
    have hd := congrFun hc d7
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      normBasis25, polyToE32, LinearMap.coe_mk, AddHom.coe_mk] at hd
    rw [Finset.sum_eq_single (7 : Fin 8)] at hd
    · dsimp [d7] at hd; rw [(htri 7).2, mul_one] at hd; exact hd
    · intro j _ hj7
      have hj_lt : j < 7 := lt_of_le_of_ne (Fin.le_last j) hj7
      dsimp [d7]; rw [(htri j).1 _ (hmono hj_lt), mul_zero]
    · intro hnot; exact (hnot (Finset.mem_univ 7)).elim
  | succ m ih =>
    intro _ idx hidx
    by_cases hgt : 7 - m ≤ idx.val
    · exact ih (by omega) idx hgt
    · let d_idx : Fin 33 := ⟨wirePivotDeg s idx, Nat.lt_succ_of_le (hle32 idx)⟩
      have hd := congrFun hc d_idx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        normBasis25, polyToE32, LinearMap.coe_mk, AddHom.coe_mk] at hd
      rw [Finset.sum_eq_single idx] at hd
      · dsimp [d_idx] at hd; rw [(htri idx).2, mul_one] at hd; exact hd
      · intro j _ hj_ne
        rcases lt_trichotomy j.val idx.val with hlt | hval_eq | hgt_j
        · dsimp [d_idx]; rw [(htri j).1 _ (hmono hlt), mul_zero]
        · exact (hj_ne (Fin.ext hval_eq)).elim
        · rw [ih (by omega) j (by omega), zero_mul]
      · intro hnot; exact (hnot (Finset.mem_univ idx)).elim

def normProj25 (s : Rank32.Shape) (u : Fin 25 → ℝ) : Mat33 :=
  projOfFrame (gramSchmidt8 (normBasis25 s u))

theorem continuous_normProj25 (s : Rank32.Shape) : Continuous (normProj25 s) := by
  unfold normProj25
  have hnb_cont : Continuous (normBasis25 s) := pmap_continuous (pmap_normBasis25 s)
  let S_im : Set (Fin 8 → E32) := Set.range (normBasis25 s)
  have hS_li : ∀ G ∈ S_im, LinearIndependent ℝ G :=
    fun G ⟨u, hu⟩ => hu ▸ linearIndependent_normBasis25 s u
  have hgs : ContinuousOn (fun G => projOfFrame (gramSchmidt8 G)) S_im :=
    cont_projOfFrame.continuousOn.comp (contOn_gramSchmidt8 hS_li) (mapsTo_univ _ _)
  exact hgs.comp_continuous hnb_cont (fun u => ⟨u, rfl⟩)

theorem semi_and_dimension_normProj25_image (s : Rank32.Shape) {Sig0 : Set (Fin 25 → ℝ)}
    (hSig0 : Semi (fun u => u ∈ Sig0)) :
    Semi (fun P => P ∈ normProj25 s '' Sig0) ∧
    dimension (normProj25 s '' Sig0) ≤ dimension Sig0 ∧
    dimension (closure (normProj25 s '' Sig0)) ≤ dimension Sig0 := by
  let Γ : Set ((Fin 25 → ℝ) × Mat33) :=
    {z | z.1 ∈ Sig0 ∧ z.2 ∈ Gr8 ∧ ∀ i : Fin 8,
      matVec33 z.2 (normBasis25 s z.1 i) = normBasis25 s z.1 i}
  have hΓ_semi : Semi (fun z => z ∈ Γ) := by
    refine (hSig0.preimage PMap.fst).and ((semi_Gr8.preimage PMap.snd).and ?_)
    refine Semi.all_finite fun i => ?_
    have hw : PMap (fun z : (Fin 25 → ℝ) × Mat33 => normBasis25 s z.1 i) :=
      ((PMap.proj i).comp (pmap_normBasis25 s)).comp PMap.fst
    exact semi_eq (pmap_matVec33.comp (PMap.snd.prod hw)) hw
  have hΓ_iff : ∀ u P, (u, P) ∈ Γ ↔ u ∈ Sig0 ∧ P = normProj25 s u := by
    intro u P
    constructor
    · rintro ⟨hu, hPg, hfix⟩
      exact ⟨hu, (eq_projOfFrame_gramSchmidt8_of_fixes hPg
        (linearIndependent_normBasis25 s u) hfix).2⟩
    · rintro ⟨hu, rfl⟩
      obtain ⟨hfr, hsp⟩ := span_gramSchmidt8 (linearIndependent_normBasis25 s u)
      refine ⟨hu, ⟨gramSchmidt8 (normBasis25 s u), hfr, rfl⟩, fun i => ?_⟩
      rw [← mem_subspaceOfProj_iff]
      unfold normProj25
      rw [subspaceOfProj_projOfFrame hfr, hsp]
      exact Submodule.subset_span ⟨i, rfl⟩
  have himg_eq : (LinearMap.snd ℝ (Fin 25 → ℝ) Mat33) '' Γ = normProj25 s '' Sig0 := by
    ext P
    constructor
    · rintro ⟨⟨u, Q⟩, hmem, hQ⟩
      change Q = P at hQ
      obtain ⟨hu, hQP⟩ := (hΓ_iff u Q).mp hmem
      exact ⟨u, hu, hQP.symm.trans hQ⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨(u, normProj25 s u), (hΓ_iff u _).mpr ⟨hu, rfl⟩, rfl⟩
  have hsemi_im : Semi (fun P => P ∈ normProj25 s '' Sig0) := by
    rw [← himg_eq]
    exact semi_image hΓ_semi (PMap.linear (LinearMap.snd ℝ (Fin 25 → ℝ) Mat33))
  have hsub : Prod.fst '' Γ ⊆ Sig0 := by
    rintro _ ⟨⟨u, P⟩, h, rfl⟩; exact ((hΓ_iff u P).mp h).1
  have huniq : ∀ u : Fin 25 → ℝ, {P : Mat33 | (u, P) ∈ Γ}.Subsingleton := by
    intro u P₁ h1 P₂ h2
    exact (((hΓ_iff u P₁).mp h1).2).trans (((hΓ_iff u P₂).mp h2).2).symm
  have hdim_im : dimension (normProj25 s '' Sig0) ≤ dimension Sig0 := by
    rw [← himg_eq]
    exact (dimension_linear_image_le _ Γ).trans
      (dimension_unique_fiber_le hSig0 hΓ_semi hsub huniq)
  exact ⟨hsemi_im, hdim_im, (dimension_closure_le hsemi_im).trans hdim_im⟩

theorem actualSpaces_subset_range_normProj25 (s : Rank32.Shape) :
    (match s with
     | .square16 => ActualSpacesA
     | .product20 => ActualSpacesB
     | .product24 => ActualSpacesC) ⊆ Set.range (normProj25 s) := by
  intro P hP
  have hiff : P ∈ (match s with
      | .square16 => ActualSpacesA
      | .product20 => ActualSpacesB
      | .product24 => ActualSpacesC) ↔
      P ∈ Gr8 ∧ ∃ v : Fin 27 → ℝ, ∀ i : Fin 8,
        matVec33 P (wireBasis8 s v i) = wireBasis8 s v i := by
    cases s
    · exact mem_ActualSpaces_iff_wireBasis8 .square16 P
    · exact mem_ActualSpaces_iff_wireBasis8 .product20 P
    · exact mem_ActualSpaces_iff_wireBasis8 .product24 P
  obtain ⟨hPg, v, hfix⟩ := hiff.mp hP
  let p := padGate27 v
  let u := reparam35To25 s p
  have hsubP := (eq_projOfFrame_gramSchmidt8_of_fixes hPg
    (linearIndependent_wireBasis8 s v) hfix).1
  have hspan_poly := span_wirePolyBasis35_eq_normPolyBasis25 s p
  have hspan_E32 : Submodule.span ℝ (Set.range (wireBasis8 s v)) =
      Submodule.span ℝ (Set.range (normBasis25 s u)) := by
    have h1 := congrArg (Submodule.map polyToE32) hspan_poly
    rw [Submodule.map_span, Submodule.map_span, ← Set.range_comp, ← Set.range_comp] at h1
    exact h1
  have hfix_norm : ∀ i : Fin 8, matVec33 P (normBasis25 s u i) = normBasis25 s u i := by
    intro i
    rw [← mem_subspaceOfProj_iff, hsubP, hspan_E32]
    exact Submodule.subset_span ⟨i, rfl⟩
  exact ⟨u, ((eq_projOfFrame_gramSchmidt8_of_fixes hPg
    (linearIndependent_normBasis25 s u) hfix_norm).2).symm⟩

theorem dimension_Omega_le_25 :
    dimension ActualSpacesA ≤ 25 ∧
    dimension ActualSpacesB ≤ 25 ∧
    dimension ActualSpacesC ≤ 25 ∧
    dimension OmegaA ≤ 25 ∧
    dimension OmegaB ≤ 25 ∧
    dimension OmegaC ≤ 25 ∧
    dimension OmegaUnion ≤ 25 := by
  have hbound : ∀ s : Rank32.Shape,
      dimension (match s with
        | .square16 => ActualSpacesA
        | .product20 => ActualSpacesB
        | .product24 => ActualSpacesC) ≤ 25 := by
    intro s
    have hsub : (match s with
        | Rank32.Shape.square16 => ActualSpacesA
        | Rank32.Shape.product20 => ActualSpacesB
        | Rank32.Shape.product24 => ActualSpacesC) ⊆
        normProj25 s '' (Set.univ : Set (Fin 25 → ℝ)) := by
      simpa [Set.image_univ] using actualSpaces_subset_range_normProj25 s
    exact (dimension_subset_le hsub).trans
      (((semi_and_dimension_normProj25_image s (Semi.const True)).2.1).trans
        (dimension_model_le 25 Set.univ))
  have hA := hbound .square16
  have hB := hbound .product20
  have hC := hbound .product24
  have hOA : dimension OmegaA ≤ 25 := (dimension_closure_le semi_ActualSpacesA).trans hA
  have hOB : dimension OmegaB ≤ 25 := (dimension_closure_le semi_ActualSpacesB).trans hB
  have hOC : dimension OmegaC ≤ 25 := (dimension_closure_le semi_ActualSpacesC).trans hC
  have hOU : dimension OmegaUnion ≤ 25 :=
    dimension_union_le (semi_OmegaA.or semi_OmegaB)
      (dimension_union_le semi_OmegaA hOA hOB) hOC
  exact ⟨hA, hB, hC, hOA, hOB, hOC, hOU⟩

/-! ### Part III: Grassmannian Pivot Strata, Output-Cone Bound & Generic Target Avoidance -/

def outputCone (Sig : Set Mat33) : Set E32 :=
  {x | ∃ P ∈ Sig, matVec33 P x = x}

theorem semi_outputCone {Sig : Set Mat33} (hSig : Semi (fun P => P ∈ Sig)) :
    Semi (fun x => x ∈ outputCone Sig) := by
  have hrel : Semi (fun z : E32 × Mat33 => z.2 ∈ Sig ∧ matVec33 z.2 z.1 = z.1) :=
    (hSig.preimage PMap.snd).and (semi_eq (pmap_matVec33.comp (PMap.snd.prod PMap.fst)) PMap.fst)
  exact hrel.exists_vector

private def evalPivots {r : ℕ} (piv : Fin r → Fin 33) : E32 →ₗ[ℝ] Model r where
  toFun x j := x (piv j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma exists_coord_pivots_inj :
    ∀ (r : ℕ) (b : Fin r → E32), LinearIndependent ℝ b →
      ∃ piv : Fin r → Fin 33,
        ∀ z ∈ Submodule.span ℝ (Set.range b), evalPivots piv z = 0 → z = 0
  | 0, b, _ => by
      refine ⟨Fin.elim0, fun z hz _ => ?_⟩
      have hbot : Submodule.span ℝ (Set.range b) = ⊥ := by
        rw [Set.range_eq_empty, Submodule.span_empty]
      rw [hbot, Submodule.mem_bot] at hz
      exact hz
  | r + 1, b, hli => by
      let b_init : Fin r → E32 := fun j => b j.castSucc
      have hli_init : LinearIndependent ℝ b_init :=
        hli.comp Fin.castSucc (Fin.castSucc_injective r)
      obtain ⟨piv₀, hpiv₀⟩ := exists_coord_pivots_inj r b_init hli_init
      let W₀ := Submodule.span ℝ (Set.range b_init)
      let res₀ : W₀ →ₗ[ℝ] Model r := (evalPivots piv₀).comp W₀.subtype
      have hres₀_inj : Function.Injective res₀ := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        rintro ⟨z, hz⟩ hker
        ext
        exact congrFun (hpiv₀ z hz hker) _
      have hrW₀ : Module.finrank ℝ W₀ = r := by
        rw [finrank_span_eq_card hli_init, Fintype.card_fin]
      have hrM : Module.finrank ℝ (Model r) = r := by simp [Model]
      have hrange_top : LinearMap.range res₀ = ⊤ := by
        apply Submodule.eq_top_of_finrank_eq
        rw [LinearMap.finrank_range_of_inj hres₀_inj, hrW₀, hrM]
      have hmem_top : evalPivots piv₀ (b (Fin.last r)) ∈ LinearMap.range res₀ := by
        rw [hrange_top]; exact Submodule.mem_top
      obtain ⟨⟨w₀, hw₀⟩, hw₀_eq⟩ := hmem_top
      have hblast_not_W₀ : b (Fin.last r) ∉ W₀ := by
        intro hmem
        have hz_comb : ∀ z ∈ W₀, ∃ c : Fin r → ℝ, z = ∑ j : Fin r, c j • b_init j := by
          intro z hz
          induction hz using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨j₀, rfl⟩
            refine ⟨fun j => if j = j₀ then 1 else 0, ?_⟩
            simp
          | zero => exact ⟨0, by simp⟩
          | add x y _ _ ihx ihy =>
            rcases ihx with ⟨c₁, rfl⟩; rcases ihy with ⟨c₂, rfl⟩
            refine ⟨c₁ + c₂, ?_⟩
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => (add_smul (c₁ j) (c₂ j) (b_init j)).symm
          | smul a x _ ihx =>
            rcases ihx with ⟨c₁, rfl⟩
            refine ⟨a • c₁, ?_⟩
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun j _ => (mul_smul a (c₁ j) (b_init j)).symm
        obtain ⟨c, hc⟩ := hz_comb (b (Fin.last r)) hmem
        let d : Fin (r + 1) → ℝ := Fin.snoc c (-1)
        have hd_sum : ∑ i : Fin (r + 1), d i • b i = 0 := by
          rw [Fin.sum_univ_castSucc]
          simp only [d, Fin.snoc_castSucc, Fin.snoc_last, neg_one_smul]
          change (∑ j : Fin r, c j • b_init j) + -(b (Fin.last r)) = 0
          rw [← hc, add_neg_cancel]
        have hd_last := Fintype.linearIndependent_iff.mp hli d hd_sum (Fin.last r)
        simp [d] at hd_last
      have hdiff_ne : b (Fin.last r) - w₀ ≠ 0 :=
        sub_ne_zero.mpr fun heq => hblast_not_W₀ (heq.symm ▸ hw₀)
      have hex_k : ∃ k₀ : Fin 33, (b (Fin.last r) - w₀) k₀ ≠ 0 := by
        by_contra hall; push Not at hall; exact hdiff_ne (funext hall)
      obtain ⟨k₀, hk₀⟩ := hex_k
      have hz_decomp : ∀ w ∈ Submodule.span ℝ (Set.range b),
          ∃ (z₀ : E32) (a : ℝ), z₀ ∈ W₀ ∧ w = z₀ + a • b (Fin.last r) := by
        intro w hw
        induction hw using Submodule.span_induction with
        | mem x hx =>
          rcases hx with ⟨i, rfl⟩
          rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
          · exact ⟨b_init j, 0, Submodule.subset_span ⟨j, rfl⟩, by simp [b_init]⟩
          · exact ⟨0, 1, Submodule.zero_mem W₀, by simp⟩
        | zero =>
          exact ⟨0, 0, Submodule.zero_mem W₀, by simp⟩
        | add x y _ _ ihx ihy =>
          rcases ihx with ⟨z₁, a₁, hz₁, rfl⟩
          rcases ihy with ⟨z₂, a₂, hz₂, rfl⟩
          refine ⟨z₁ + z₂, a₁ + a₂, Submodule.add_mem W₀ hz₁ hz₂, ?_⟩
          rw [add_smul]; abel
        | smul c x _ ihx =>
          rcases ihx with ⟨z₁, a₁, hz₁, rfl⟩
          refine ⟨c • z₁, c * a₁, Submodule.smul_mem W₀ c hz₁, ?_⟩
          rw [smul_add, mul_smul]
      let piv1 : Fin (r + 1) → Fin 33 := Fin.snoc piv₀ k₀
      refine ⟨piv1, fun z hz hker => ?_⟩
      obtain ⟨z₀, a, hz₀W, rfl⟩ := hz_decomp z hz
      have hzw_mem : z₀ + a • w₀ ∈ W₀ :=
        Submodule.add_mem W₀ hz₀W (Submodule.smul_mem W₀ a hw₀)
      have hz_rewrite : z₀ + a • b (Fin.last r) = (z₀ + a • w₀) + a • (b (Fin.last r) - w₀) := by
        ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      have hpiv₀_z : evalPivots piv₀ (z₀ + a • w₀) = 0 := by
        ext j
        have hj := congrFun hker j.castSucc
        change (z₀ + a • b (Fin.last r)) (piv1 j.castSucc) = 0 at hj
        have hsnoc_j : piv1 j.castSucc = piv₀ j := by dsimp [piv1]; simp
        rw [hsnoc_j, hz_rewrite] at hj
        have hbw0 : (b (Fin.last r) - w₀) (piv₀ j) = 0 := by
          have := congrFun hw₀_eq j
          change w₀ (piv₀ j) = b (Fin.last r) (piv₀ j) at this
          simp [this]
        simpa [evalPivots, hbw0] using hj
      have hzw_zero : z₀ + a • w₀ = 0 := hpiv₀ (z₀ + a • w₀) hzw_mem hpiv₀_z
      have hlast_z := congrFun hker (Fin.last r)
      change (z₀ + a • b (Fin.last r)) (piv1 (Fin.last r)) = 0 at hlast_z
      have hsnoc_l : piv1 (Fin.last r) = k₀ := by dsimp [piv1]; simp
      rw [hsnoc_l, hz_rewrite, hzw_zero, zero_add] at hlast_z
      simp only [Pi.smul_apply, smul_eq_mul] at hlast_z
      have ha0 : a = 0 := (mul_eq_zero.mp hlast_z).resolve_right hk₀
      rw [hz_rewrite, hzw_zero, ha0, zero_smul, add_zero]

theorem dimension_outputCone_le_add_8 {Sig : Set Mat33}
    (hSig_Gr : Sig ⊆ Gr8) (hSig : Semi (fun P => P ∈ Sig)) :
    dimension (outputCone Sig) ≤ dimension Sig + 8 := by
  let Sig_piv (piv : Fin 8 → Fin 33) : Set Mat33 :=
    {P | P ∈ Sig ∧ ¬ ∃ z : E32, z ≠ 0 ∧ matVec33 P z = z ∧ ∀ j : Fin 8, z (piv j) = 0}
  have hSig_piv_semi : ∀ piv : Fin 8 → Fin 33, Semi (fun P => P ∈ Sig_piv piv) := by
    intro piv
    have hbad : Semi (fun Pz : Mat33 × E32 =>
        Pz.2 ≠ 0 ∧ matVec33 Pz.1 Pz.2 = Pz.2 ∧ ∀ j : Fin 8, Pz.2 (piv j) = 0) :=
      ((semi_eq PMap.snd (PMap.const 0)).neg).and
        ((semi_eq (pmap_matVec33.comp (PMap.fst.prod PMap.snd)) PMap.snd).and
          (Semi.all_finite fun j => ((isPoly_coord (piv j)).comp PMap.snd).eq (IsPoly.const 0)))
    exact hSig.and hbad.exists_vector.neg
  have hSig_cover : Sig ⊆ ⋃ piv : Fin 8 → Fin 33, Sig_piv piv := by
    intro P hP
    obtain ⟨F, hF, rfl⟩ := hSig_Gr hP
    obtain ⟨piv, hpiv⟩ := exists_coord_pivots_inj 8 F (isFrame8_linearIndependent hF)
    rw [Set.mem_iUnion]
    refine ⟨piv, hP, ?_⟩
    rintro ⟨z, hz_ne, hz_fix, hz_piv0⟩
    have hz_span : z ∈ Submodule.span ℝ (Set.range F) := by
      rw [← subspaceOfProj_projOfFrame hF, mem_subspaceOfProj_iff]
      exact hz_fix
    exact hz_ne (hpiv z hz_span (funext hz_piv0))
  let Cone_piv (piv : Fin 8 → Fin 33) : Set E32 :=
    {x | ∃ P ∈ Sig_piv piv, matVec33 P x = x}
  have hcone_eq : outputCone Sig = ⋃ piv : Fin 8 → Fin 33, Cone_piv piv := by
    ext x
    simp only [outputCone, Cone_piv, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨P, hP, hfix⟩
      obtain ⟨piv, hpiv⟩ := Set.mem_iUnion.mp (hSig_cover hP)
      exact ⟨piv, P, hpiv, hfix⟩
    · rintro ⟨piv, P, hpiv, hfix⟩
      exact ⟨P, hpiv.1, hfix⟩
  rw [hcone_eq]
  refine dimension_iUnion_fintype_le Cone_piv
    (fun piv => semi_outputCone (hSig_piv_semi piv)) (fun piv => ?_)
  let Γ : Set ((Mat33 × Model 8) × E32) :=
    {w | w.1.1 ∈ Sig_piv piv ∧ matVec33 w.1.1 w.2 = w.2 ∧ ∀ j : Fin 8, w.2 (piv j) = w.1.2 j}
  have hP_map : PMap (fun w : (Mat33 × Model 8) × E32 => w.1.1) := PMap.fst.comp PMap.fst
  have hc_map : PMap (fun w : (Mat33 × Model 8) × E32 => w.1.2) := PMap.snd.comp PMap.fst
  have hx_map : PMap (fun w : (Mat33 × Model 8) × E32 => w.2) := PMap.snd
  have hΓ_semi : Semi (fun w => w ∈ Γ) :=
    ((hSig_piv_semi piv).preimage hP_map).and
      ((semi_eq (pmap_matVec33.comp (hP_map.prod hx_map)) hx_map).and
        (Semi.all_finite fun j =>
          ((isPoly_coord (piv j)).comp hx_map).eq ((isPoly_coord j).comp hc_map)))
  have hBase_semi : Semi (fun pc : Mat33 × Model 8 => pc ∈ Sig_piv piv ×ˢ (Set.univ : Set (Model 8))) := by
    simpa only [Set.mem_prod, Set.mem_univ, and_true] using ((hSig_piv_semi piv).preimage PMap.fst)
  have hsub : Prod.fst '' Γ ⊆ Sig_piv piv ×ˢ (Set.univ : Set (Model 8)) := by
    rintro _ ⟨⟨⟨P, _⟩, _⟩, hw, rfl⟩; exact ⟨hw.1, trivial⟩
  have huniq : ∀ pc : Mat33 × Model 8, {x : E32 | (pc, x) ∈ Γ}.Subsingleton := by
    rintro ⟨P, c⟩ x₁ hx₁ x₂ hx₂
    by_contra hne
    have hdiff_ne : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_fix : matVec33 P (x₁ - x₂) = x₁ - x₂ := by
      change matVec33Lin P (x₁ - x₂) = x₁ - x₂
      rw [map_sub]
      change matVec33 P x₁ - matVec33 P x₂ = x₁ - x₂
      rw [hx₁.2.1, hx₂.2.1]
    have hdiff_piv : ∀ j : Fin 8, (x₁ - x₂) (piv j) = 0 := by
      intro j
      have h1j : x₁ (piv j) = c j := hx₁.2.2 j
      have h2j : x₂ (piv j) = c j := hx₂.2.2 j
      change x₁ (piv j) - x₂ (piv j) = 0
      rw [h1j, h2j, sub_self]
    exact hx₁.1.2 ⟨x₁ - x₂, hdiff_ne, hdiff_fix, hdiff_piv⟩
  have himg : (LinearMap.snd ℝ (Mat33 × Model 8) E32) '' Γ = Cone_piv piv := by
    ext x
    simp only [LinearMap.snd_apply, Set.mem_image, Γ, Cone_piv, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨⟨P, _⟩, _⟩, ⟨hP, hfix, _⟩, rfl⟩
      exact ⟨P, hP, hfix⟩
    · rintro ⟨P, hP, hfix⟩
      exact ⟨((P, fun j => x (piv j)), x), ⟨hP, hfix, fun _ => rfl⟩, rfl⟩
  rw [← himg]
  calc dimension ((LinearMap.snd ℝ (Mat33 × Model 8) E32) '' Γ)
      ≤ dimension Γ := dimension_linear_image_le _ Γ
    _ ≤ dimension (Sig_piv piv ×ˢ (Set.univ : Set (Model 8))) :=
        dimension_unique_fiber_le hBase_semi hΓ_semi hsub huniq
    _ ≤ dimension (Sig_piv piv) + 8 := dimension_prod_univ_model_le 8 (Sig_piv piv)
    _ ≤ dimension Sig + 8 := Nat.add_le_add_right
        (dimension_subset_le (show Sig_piv piv ⊆ Sig from fun _ h => h.1)) 8

theorem exists_independent_target_avoiding_dim24 {Sig : Set Mat33}
    (hSig_Gr : Sig ⊆ Gr8) (hSig : Semi (fun P => P ∈ Sig)) (hdim : dimension Sig ≤ 24) :
    interior (closure (outputCone Sig)) = ∅ ∧
    ∃ p : E32,
      0 < p (Fin.last 32) ∧
      AlgebraicIndependent ℚ p ∧
      p ∉ closure (outputCone Sig) ∧
      (∀ P ∈ Sig, matVec33 P p ≠ p) ∧
      (∀ P ∈ Sig, collarSection p P ≠ 0) := by
  have hcone_dim : dimension (outputCone Sig) ≤ 32 :=
    (dimension_outputCone_le_add_8 hSig_Gr hSig).trans (by omega)
  have hnoint : interior (closure (outputCone Sig)) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro x hx
    have hne : (interior (outputCone Sig)).Nonempty :=
      interior_of_closure (semi_outputCone hSig) ⟨x, hx⟩
    let id33 : E32 →ₗ[ℝ] Model 33 := LinearMap.id
    have hshows : ShowsDim (outputCone Sig) 33 := ⟨id33, by simpa [id33] using hne⟩
    have hle33 : 33 ≤ dimension (outputCone Sig) := ShowsDim.le hshows
    omega
  let U : Set E32 := {p : E32 | 0 < p (Fin.last 32)} ∩ (closure (outputCone Sig))ᶜ
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const (continuous_apply (Fin.last 32))).inter
      isClosed_closure.isOpen_compl
  have hU_ne : U.Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    have hsub : {p : E32 | 0 < p (Fin.last 32)} ⊆ closure (outputCone Sig) := by
      intro p hp
      by_contra hnot
      exact Set.eq_empty_iff_forall_notMem.mp hempty p ⟨hp, hnot⟩
    have he32 : e32 ∈ {p : E32 | 0 < p (Fin.last 32)} := by
      change (0 : ℝ) < e32 (Fin.last 32)
      simp [e32, ebasis]
    have hin : e32 ∈ interior (closure (outputCone Sig)) :=
      interior_maximal hsub (isOpen_lt continuous_const (continuous_apply (Fin.last 32))) he32
    rw [hnoint] at hin
    exact hin
  obtain ⟨p, ⟨hp_pos, hp_not_cl⟩, hp_ind⟩ :=
    dense_iff_inter_open.mp OrderedB.independent_dense U hU_open hU_ne
  have hp_not_fix : ∀ P ∈ Sig, matVec33 P p ≠ p := by
    intro P hP hfix
    exact hp_not_cl (subset_closure ⟨P, hP, hfix⟩)
  have hp_nz : ∀ P ∈ Sig, collarSection p P ≠ 0 := by
    intro P hP h0
    exact hp_not_fix P hP (((collarSection_zero_iff hp_pos (hSig_Gr hP)).1).mp h0)
  exact ⟨hnoint, p, hp_pos, hp_ind, hp_not_cl, hp_not_fix, hp_nz⟩

/-! ### Part IV: Direct `OrderedB.raw` Fiber ↔ `ActualSpacesB` Parity Bridge -/

def orderedBProj (w : OrderedB.Slots ℝ) : Mat33 :=
  projOfPolySpace (BCWire.B.parse (OrderedB.coefficients w 0 1)).head.rows

theorem orderedBProj_mem_ActualSpacesB (w : OrderedB.Slots ℝ) :
    orderedBProj w ∈ ActualSpacesB :=
  ⟨BCWire.B.parse (OrderedB.coefficients w 0 1), rfl, rfl⟩

theorem orderedB_fiber_hits_ActualSpacesB {p : E32} (hp : 0 < p (Fin.last 32))
    (h_ind : AlgebraicIndependent ℚ p) :
    (Finite (ReflectionB.Fiber p) ∧ (Even (Nat.card (ReflectionB.Fiber p)) ↔ Even OrderedB.N)) ∧
    ∀ u : ReflectionB.Fiber p,
      orderedBProj u.val ∈ ActualSpacesB ∧
      matVec33 (orderedBProj u.val) p = p ∧
      collarSection p (orderedBProj u.val) = 0 := by
  refine ⟨⟨(ReflectionB.actual_counts h_ind).2.1, ReflectionB.real_even_iff h_ind⟩, fun u => ?_⟩
  have hmemB : orderedBProj u.val ∈ ActualSpacesB := orderedBProj_mem_ActualSpacesB u.val
  have hGr : orderedBProj u.val ∈ Gr8 := ActualSpacesB_subset_Gr8 hmemB
  have hp_eq : polyToE32 (OrderedB.raw u.val) = p := by
    ext k
    change (OrderedB.raw u.val).coeff k.val = p k
    exact congrFun u.property k
  have hraw_mem : OrderedB.raw u.val ∈
      (BCWire.B.parse (OrderedB.coefficients u.val 0 1)).head.rows := by
    rw [OrderedB.raw_wire, ← wirePolyBasis35_span_B (OrderedB.coefficients u.val 0 1)]
    exact wire_mem_span_wirePolyBasis35 .product20 (OrderedB.coefficients u.val 0 1)
  have hfix : matVec33 (orderedBProj u.val) p = p := by
    rw [← mem_subspaceOfProj_iff]
    unfold orderedBProj
    have h8 : Module.finrank ℝ
        (Submodule.map polyToE32 (BCWire.B.parse (OrderedB.coefficients u.val 0 1)).head.rows) = 8 := by
      rw [← wirePolyBasis35_span_B, Submodule.map_span, ← Set.range_comp]
      change Module.finrank ℝ (Submodule.span ℝ (Set.range
        (wireBasis35 .product20 (OrderedB.coefficients u.val 0 1)))) = 8
      rw [finrank_span_eq_card (linearIndependent_wireBasis35 .product20 _), Fintype.card_fin]
    unfold projOfPolySpace
    rw [(projOfSubspace8_spec h8).2]
    exact ⟨OrderedB.raw u.val, hraw_mem, hp_eq⟩
  exact ⟨hmemB, hfix, ((collarSection_zero_iff hp hGr).1).mpr hfix⟩

end
end MultiplicationBudget.DropUnion
