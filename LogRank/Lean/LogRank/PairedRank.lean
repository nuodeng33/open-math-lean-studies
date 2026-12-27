module

public import LogRank.SpaceCalculus

/-!
A rank inequality for two lists of functions with a bilinear
identity, allowing independent error spaces on the two domains.
The increment is computed after quotienting out these spaces.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Paired

open ProductGrowth Matrix Module Finset
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]

def family (f : I → X → ℝ) : Space X := Submodule.span ℝ (Set.range f)

def inc (A B : Space X) := dim (A ⊔ B) - dim A

omit [Fintype I] [Fintype J] [Fintype X] in
theorem family_join (u : I → X → ℝ) (v : J → X → ℝ) :
    family (Sum.elim u v) = family u ⊔ family v := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (sup_le
    (Submodule.span_mono ?_) (Submodule.span_mono ?_))
  · rintro _ ⟨i,rfl⟩
    cases i with
    | inl i =>
      exact (le_sup_left : family u ≤ family u ⊔ family v)
        (Submodule.subset_span (Set.mem_range_self _))
    | inr j =>
      exact (le_sup_right : family v ≤ family u ⊔ family v)
        (Submodule.subset_span (Set.mem_range_self _))
  · rintro _ ⟨i,rfl⟩
    exact ⟨Sum.inl i,rfl⟩
  rintro _ ⟨j,rfl⟩
  exact ⟨Sum.inr j,rfl⟩

/-- Vanishing of a paired sum places both dimensions under a
single budget equal to the length of the list. -/
theorem rank_zero (u : I → X → ℝ) (v : I → Y → ℝ)
    (h : ∀ x y, ∑ i, u i x * v i y = 0) :
    dim (family u) + dim (family v) ≤ Fintype.card I := by
  let A := Matrix.of fun x i => u i x
  let B := Matrix.of v
  have he : A * B = 0 := by ext x y; exact h x y
  have ha := rank_add_rank_le_card_of_mul_eq_zero he
  rw [← finrank_span_range_col A,← finrank_span_range_row B] at ha
  exact ha

omit [Fintype Y] in
theorem describe (L : Space X) (F : X → Y → ℝ) (hF : ∀ y, (fun x => F x y) ∈ L) :
    ∃ (u : Fin (finrank ℝ L) → X → ℝ) (v : Fin (finrank ℝ L) → Y → ℝ),
      family u = L ∧ ∀ x y, ∑ i, u i x * v i y = F x y := by
  let b := finBasis ℝ L
  let z := fun y => (⟨fun x => F x y,hF y⟩ : L)
  refine ⟨L.subtype ∘ b,fun i y => b.repr (z y) i,basis_span L,fun x y => ?_⟩
  change (∑ i, (L.subtype ∘ b) i x * b.repr (z y) i) = _
  rw [show (∑ i, (L.subtype ∘ b) i x * b.repr (z y) i) =
      ∑ i, b.repr (z y) i * (L.subtype ∘ b) i x from
    sum_congr rfl fun i _ => mul_comm _ _]
  have hh := congrArg (fun t : L => t.val x) (b.sum_repr (z y))
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  exact hh

theorem rank_mod (u : I → X → ℝ) (v : I → Y → ℝ)
    (A : Space X) (B : Space Y) (L R : X → Y → ℝ)
    (hl : ∀ y, (fun x => L x y) ∈ A) (hr : ∀ x, R x ∈ B)
    (h : ∀ x y, ∑ i, u i x * v i y = L x y + R x y) :
    inc A (family u) + inc B (family v) ≤ Fintype.card I := by
  obtain ⟨a,b,ha,hab⟩ := describe A L hl
  obtain ⟨d,c,hd,hdc⟩ := describe B (fun y x => R x y) hr
  let p := Sum.elim u (Sum.elim a (-c))
  let q := Sum.elim v (Sum.elim (-b) d)
  have he (x y) : ∑ i, p i x * q i y = 0 := by
    have hc : ∑ i, c i x * d i y = R x y := by
      simpa only [mul_comm] using hdc y x
    simp only [p,q,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,
      neg_mul,mul_neg,sum_neg_distrib,hab,hc,h]
    ring
  have hh := rank_zero p q he
  simp only [p,q,family_join,ha,hd,Fintype.card_sum,Fintype.card_fin] at hh
  have h1 := ProductGrowth.mono (show A ⊔ family u ≤ family u ⊔ (A ⊔ family (-c))
    from sup_le (le_sup_left.trans le_sup_right) le_sup_left)
  have h2 := ProductGrowth.mono (show B ⊔ family v ≤ family v ⊔ (family (-b) ⊔ B)
    from sup_le (le_sup_right.trans le_sup_right) le_sup_left)
  have hx := ProductGrowth.mono (le_sup_left : A ≤ A ⊔ family u)
  have hy := ProductGrowth.mono (le_sup_left : B ≤ B ⊔ family v)
  change _ ≤ Fintype.card I + (dim A + dim B) at hh
  unfold inc
  omega

end LogRank.Paired
