import MenuBridge

/-! The finite catalogue can be extracted from a strict pointwise cover
by an arbitrary designated set of actual labels. -/

open StructureCompetition Set Topology PeriodPath
noncomputable section
namespace PeriodMenu

variable {ι H A B : Type} [Fintype ι] [AddCommGroup H] [Countable A] [Countable B]

theorem finite_bridge
    (b : unitInterval → H →+ (ι → ℝ)) (α : A → H) (θ : B → ι → ℚ)
    (ha : Function.Injective α)
    (hθ : Function.Injective fun u => project fun i => (θ u i : ℝ))
    (hb : ∀ x i, Continuous fun t => b t x i)
    (sep : ∀ t x, (∀ i, ∃ r : ℚ, b t x i = r) → x = 0)
    (hinj : Function.Injective fun p => b 1 p - b 0 p)
    (x : H) (c : ι → ℝ) (outside : ∀ u, x ≠ α u)
    (loop : project (b 1 x) = project (b 0 x))
    (actual : Set (A × B))
    (closes : ∀ i ∈ actual, chart b α θ i 1 = chart b α θ i 0)
    {ε : ℝ} (cover : ∀ t, ∃ i ∈ actual, dist (goal b x c t) (chart b α θ i t) < ε) :
    ∃ (k : ℕ) (e : Fin (k+1) → A × B), Function.Injective e ∧
      (∀ j, e j ∈ actual) ∧
      Prices (catalogue b α θ e) (goal b x c) ε ∧
      Advantage (catalogue b α θ e) (goal b x c) ε := by
  classical
  let U : actual → Set unitInterval := fun j =>
    {t | dist (goal b x c t) (chart b α θ j.val t) < ε}
  have hop (j : actual) : IsOpen (U j) := by
    have hc : Continuous (chart b α θ j.val) := catalogue_cont b α θ Subtype.val hb j
    exact isOpen_lt ((goal_cont b x c hb).dist hc) continuous_const
  have hc : (univ : Set unitInterval) ⊆ ⋃ j, U j := by
    intro t _
    obtain ⟨j,hj,ht⟩ := cover t
    exact mem_iUnion.mpr ⟨⟨j,hj⟩,ht⟩
  obtain ⟨T,ht⟩ := isCompact_univ.elim_finite_subcover U hop hc
  have hn : T.Nonempty := by
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (ht (mem_univ 0))
    exact ⟨i,hi⟩
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_pos.mpr hn).ne'
  let E : Fin (k+1) ≃ T := (Finset.equivFinOfCardEq hk).symm
  let e : Fin (k+1) → A × B := fun j => (E j).val.val
  have hi : Function.Injective e := fun _ _ h =>
    E.injective (Subtype.ext (Subtype.ext h))
  have ha' (j : Fin (k+1)) : e j ∈ actual := (E j).val.property
  refine ⟨k,e,hi,ha',additive_bridge b α θ ha hθ hb sep hinj x c outside loop
    e hi (fun j => closes (e j) (ha' j)) ?_⟩
  intro t
  obtain ⟨i,hi',hie⟩ := mem_iUnion₂.mp (ht (mem_univ t))
  obtain ⟨j,hj⟩ := E.surjective ⟨i,hi'⟩
  refine ⟨j,?_⟩
  change dist (goal b x c t) (chart b α θ (E j).val.val t) ≤ ε
  rw [hj]
  exact le_of_lt hie

end PeriodMenu
