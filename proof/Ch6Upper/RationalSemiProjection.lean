module

public import StructureCompetition.RealProjection.Coordinates
public import Ch6Upper.GenericFiniteFibers
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Topology.Algebra.MvPolynomial

/-! Rational sign projection (`TYPICAL-COST.md` §1, pp. 117–118): retains the prime
field `ℚ` throughout quantifier elimination, yielding both local sign-constancy patches
(`uniform_patch`) and rational coefficient obstructions (`rational_obstruction`). -/
@[expose] public section

namespace Ch6Upper.TypicalCost

open Set Filter Topology StructureCompetition.RealProjection
open scoped Polynomial Classical
noncomputable section

def RatSemi {ι : Type} (P : (ι → ℝ) → Prop) : Prop :=
  ∃ S : Finset (MvPolynomial ι ℚ), ∀ x y,
    Agrees S (MvPolynomial.aeval x).toRingHom (MvPolynomial.aeval y).toRingHom →
      (P x ↔ P y)

namespace RatSemi
variable {ι κ : Type} {P Q : (ι → ℝ) → Prop}

theorem congr (h : RatSemi P) (he : ∀ x, P x ↔ Q x) : RatSemi Q :=
  (funext fun x => propext (he x)) ▸ h

theorem neg (h : RatSemi P) : RatSemi (fun x => ¬ P x) := by
  obtain ⟨S, hS⟩ := h
  exact ⟨S, fun x y hxy => not_congr (hS x y hxy)⟩

theorem and (hP : RatSemi P) (hQ : RatSemi Q) : RatSemi (fun x => P x ∧ Q x) := by
  obtain ⟨S₁, h₁⟩ := hP
  obtain ⟨S₂, h₂⟩ := hQ
  refine ⟨S₁ ∪ S₂, fun x y hxy => and_congr (h₁ x y ?_) (h₂ x y ?_)⟩
  · exact fun q hq => hxy q (Finset.mem_union_left _ hq)
  · exact fun q hq => hxy q (Finset.mem_union_right _ hq)

theorem all_finite {α : Type} [Fintype α] {R : α → (ι → ℝ) → Prop}
    (hR : ∀ a, RatSemi (R a)) : RatSemi (fun x => ∀ a, R a x) := by
  choose S hS using hR
  refine ⟨Finset.univ.biUnion S, fun x y hxy => forall_congr' fun a => hS a x y ?_⟩
  intro q hq
  exact hxy q (Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, hq⟩)

theorem precomp (g : ι → κ) (h : RatSemi P) : RatSemi (fun x : κ → ℝ => P (x ∘ g)) := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S.image (MvPolynomial.rename g), ?_⟩
  intro x y hg
  apply hS
  intro q hq
  have hh := hg _ (Finset.mem_image_of_mem (MvPolynomial.rename g) hq)
  change SameSign (MvPolynomial.aeval x (MvPolynomial.rename g q))
    (MvPolynomial.aeval y (MvPolynomial.rename g q)) at hh
  rw [MvPolynomial.aeval_rename, MvPolynomial.aeval_rename] at hh
  exact hh

theorem option_value (x : ι → ℝ) (t : ℝ) (p : MvPolynomial (Option ι) ℚ) :
    value (MvPolynomial.aeval x).toRingHom t (MvPolynomial.optionEquivLeft ℚ ι p) =
      MvPolynomial.aeval (Option.elim' t x) p := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp [value, MvPolynomial.optionEquivLeft_C]
  | add p q hp hq =>
    dsimp [value] at *
    rw [map_add, Polynomial.map_add, Polynomial.eval_add, map_add, hp, hq]
  | mul_X p i hp =>
    cases i with
    | none =>
      dsimp [value] at *
      rw [map_mul, MvPolynomial.optionEquivLeft_X_none, Polynomial.map_mul,
        Polynomial.map_X, Polynomial.eval_mul, Polynomial.eval_X,
        map_mul, MvPolynomial.aeval_X, Option.elim'_none, hp]
    | some i =>
      dsimp [value] at *
      rw [map_mul, MvPolynomial.optionEquivLeft_X_some, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.eval_mul, Polynomial.eval_C,
        map_mul, MvPolynomial.aeval_X, Option.elim'_some, hp]
      simp

theorem exists_one {P : (Option ι → ℝ) → Prop} (h : RatSemi P) :
    RatSemi (fun x : ι → ℝ => ∃ t : ℝ, P (Option.elim' t x)) := by
  obtain ⟨S, hS⟩ := h
  let poly := MvPolynomial.optionEquivLeft ℚ ι
  obtain ⟨tests, ht⟩ := project (S.image poly)
  have send (x y : ι → ℝ) (hs : Agrees tests
      (MvPolynomial.aeval x).toRingHom (MvPolynomial.aeval y).toRingHom) :
      (∃ t : ℝ, P (Option.elim' t x)) → ∃ s : ℝ, P (Option.elim' s y) := by
    rintro ⟨t, hp⟩
    obtain ⟨u, hu⟩ := ht _ _ hs t
    refine ⟨u, (hS _ _ ?_).mp hp⟩
    intro q hq
    have hg := hu _ (Finset.mem_image_of_mem poly hq)
    change SameSign (value (MvPolynomial.aeval x).toRingHom t (poly q))
      (value (MvPolynomial.aeval y).toRingHom u (poly q)) at hg
    rw [option_value, option_value] at hg
    exact hg
  exact ⟨tests, fun x y hs => ⟨send x y hs, send y x hs.symm⟩⟩

theorem exists_fin (n : ℕ) {P : (ι ⊕ Fin n → ℝ) → Prop} (h : RatSemi P) :
    RatSemi (fun x : ι → ℝ => ∃ y : Fin n → ℝ, P (Sum.elim x y)) := by
  induction n with
  | zero =>
    let g : ι ⊕ Fin 0 → ι := Sum.elim id Fin.elim0
    apply (precomp g h).congr
    intro x
    have he (y : Fin 0 → ℝ) : x ∘ g = Sum.elim x y := by
      funext i
      cases i with
      | inl i => rfl
      | inr j => exact Fin.elim0 j
    constructor
    · intro hx
      exact ⟨Fin.elim0, (he Fin.elim0) ▸ hx⟩
    · rintro ⟨y, hy⟩
      exact (he y).symm ▸ hy
  | succ n ih =>
    let g : ι ⊕ Fin (n + 1) → Option (ι ⊕ Fin n) :=
      Sum.elim (fun i => some (.inl i)) (Fin.cases none (fun i => some (.inr i)))
    have h1 := exists_one (precomp g h)
    have h2 := ih h1
    apply h2.congr
    intro x
    constructor
    · rintro ⟨y, t, ht⟩
      refine ⟨Fin.cons t y, ?_⟩
      have he : Option.elim' t (Sum.elim x y) ∘ g = Sum.elim x (Fin.cons t y) := by
        funext i
        cases i with
        | inl i => rfl
        | inr i => refine Fin.cases ?_ (fun j => ?_) i <;> simp [g]
      exact he ▸ ht
    · rintro ⟨y, hy⟩
      refine ⟨Fin.tail y, y 0, ?_⟩
      have he : Option.elim' (y 0) (Sum.elim x (Fin.tail y)) ∘ g = Sum.elim x y := by
        funext i
        cases i with
        | inl i => rfl
        | inr i => refine Fin.cases ?_ (fun j => ?_) i <;> simp [g, Fin.tail]
      exact he.symm ▸ hy

theorem aeval_continuous {ι : Type} (q : MvPolynomial ι ℚ) :
    Continuous (fun x : ι → ℝ => MvPolynomial.aeval x q) := by
  have he : (fun x : ι → ℝ => MvPolynomial.aeval x q) =
      (fun x => MvPolynomial.eval x (MvPolynomial.map (algebraMap ℚ ℝ) q)) := by
    funext x
    rw [MvPolynomial.eval_map]
    rfl
  rw [he]
  exact MvPolynomial.continuous_eval _

theorem locally_sameSign {ι : Type} (x : ι → ℝ) (q : MvPolynomial ι ℚ)
    (hr : q = 0 ∨ MvPolynomial.aeval x q ≠ 0) :
    ∀ᶠ y in 𝓝 x, SameSign (MvPolynomial.aeval x q) (MvPolynomial.aeval y q) := by
  rcases hr with rfl | hn
  · exact Filter.Eventually.of_forall (by intro y; simp [SameSign])
  have hc := (aeval_continuous q).continuousAt (x := x)
  rcases lt_or_gt_of_ne hn with hl | hh
  · filter_upwards [hc.eventually (gt_mem_nhds hl)] with y hy
    unfold SameSign
    constructor <;> constructor <;> intro h <;> linarith
  · filter_upwards [hc.eventually (lt_mem_nhds hh)] with y hy
    unfold SameSign
    constructor <;> constructor <;> intro h <;> linarith

theorem eventually_agrees_finset {ι : Type} (F : Finset (MvPolynomial ι ℚ)) (x : ι → ℝ)
    (hs : ∀ q ∈ F, ∀ᶠ y in 𝓝 x, SameSign (MvPolynomial.aeval x q) (MvPolynomial.aeval y q)) :
    ∀ᶠ y in 𝓝 x, Agrees F (MvPolynomial.aeval x).toRingHom (MvPolynomial.aeval y).toRingHom := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    exact Filter.Eventually.of_forall fun _ q hq => False.elim (Finset.notMem_empty q hq)
  | @insert a s ha ih =>
    have h1 := hs a (Finset.mem_insert_self a s)
    have h2 := ih (fun q hq => hs q (Finset.mem_insert_of_mem hq))
    filter_upwards [h1, h2] with y hy1 hy2 q hq
    rcases Finset.mem_insert.mp hq with rfl | hqs
    · exact hy1
    · exact hy2 q hqs

/-- Every `RatSemi` set on `Fin n → ℝ` admits a nonempty open subpatch inside any
nonempty open set `U` on which membership is constant (`V ⊆ A` or `Disjoint V A`). -/
theorem uniform_patch {n : ℕ} {A U : Set (Fin n → ℝ)}
    (hA : RatSemi (fun x => x ∈ A)) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ V ⊆ U, IsOpen V ∧ V.Nonempty ∧ (V ⊆ A ∨ Disjoint V A) := by
  obtain ⟨F, hF⟩ := hA
  let G := F.filter (fun q => q ≠ 0)
  let P_rat : MvPolynomial (Fin n) ℚ := ∏ q ∈ G, q
  have hP_rat_ne : P_rat ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun q hq => (Finset.mem_filter.mp hq).2)
  let P_real : MvPolynomial (Fin n) ℝ := MvPolynomial.map (algebraMap ℚ ℝ) P_rat
  have hP_real_ne : P_real ≠ 0 := by
    intro h0
    apply hP_rat_ne
    exact MvPolynomial.map_injective (algebraMap ℚ ℝ) (algebraMap ℚ ℝ).injective (by simpa [P_real] using h0)
  have hdense := (Ch6Upper.GenericFiniteFibers.isOpen_and_dense_nonzero_locus hP_real_ne).2
  obtain ⟨x₀, hx₀U, hx₀P⟩ := (dense_iff_inter_open.mp hdense) U ho hn
  have hne : ∀ q ∈ G, MvPolynomial.aeval x₀ q ≠ 0 := by
    intro q hq hz
    apply hx₀P
    rw [show P_real = MvPolynomial.map (algebraMap ℚ ℝ) P_rat from rfl, MvPolynomial.eval_map]
    change MvPolynomial.aeval x₀ P_rat = 0
    dsimp [P_rat]
    rw [map_prod]
    exact Finset.prod_eq_zero hq hz
  have hs : ∀ q ∈ F, ∀ᶠ y in 𝓝 x₀,
      SameSign (MvPolynomial.aeval x₀ q) (MvPolynomial.aeval y q) := by
    intro q hq
    apply locally_sameSign
    by_cases hq0 : q = 0
    · exact Or.inl hq0
    · exact Or.inr (hne q (Finset.mem_filter.mpr ⟨hq, hq0⟩))
  have he : ∀ᶠ y in 𝓝 x₀, Agrees F (MvPolynomial.aeval x₀).toRingHom (MvPolynomial.aeval y).toRingHom :=
    eventually_agrees_finset F x₀ hs
  obtain ⟨W, hW_sub, hWo, hx₀W⟩ := mem_nhds_iff.mp he
  let V := U ∩ W
  have hVo : IsOpen V := ho.inter hWo
  have hVn : V.Nonempty := ⟨x₀, hx₀U, hx₀W⟩
  refine ⟨V, Set.inter_subset_left, hVo, hVn, ?_⟩
  by_cases hxA : x₀ ∈ A
  · exact Or.inl fun y hy => (hF x₀ y (hW_sub hy.2)).mp hxA
  · exact Or.inr (Set.disjoint_left.mpr fun y hy hyA => hxA ((hF x₀ y (hW_sub hy.2)).mpr hyA))

end RatSemi
end
end Ch6Upper.TypicalCost
