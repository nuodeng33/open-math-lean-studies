module

public import LogRank.RelationStable

/-! The two ways to pay for a seed are a lower bound on its minimum
nonzero support or membership in the low-degree feature space.
No assumption about the distribution of parameter values is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank

open ProductGrowth Relations Matrix Finset
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {g h H a : ℕ}

def SeedDrop (f : X → Y → Bool) (H : ℕ) : Prop :=
  ∃ (S : Space X) (g : ℕ), 0 < dim S ∧ 0 < g ∧ g ≤ H ∧ Encoded S H ∧ Deficit f S g ∧
    (S ≤ Submodule.span ℝ (Set.range (features f H).col) ∨
      ∀ w ∈ S, w ≠ 0 → Fintype.card X ≤ (supp w).card * 2^H)

omit [Fintype Y] in
theorem SeedDrop.mono (hseed : SeedDrop f h) (hb : h ≤ H) : SeedDrop f H := by
  obtain ⟨S,g,hp,hg,hg',he,hd,h⟩ := hseed
  refine ⟨S,g,hp,hg,hg'.trans hb,he.mono hb,hd,?_⟩
  rcases h with h|h
  · exact Or.inl (h.trans (features_span_mono f hb))
  exact Or.inr fun w hw hz => (h w hw hz).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb))

theorem Stable.no_seed (hs : Stable f H a) (hr : 2 ≤ (bitMatrix f).rank)
    (hH : height (bitMatrix f).rank ≤ H) (ha : 132*H^4 ≤ a) :
    ¬ SeedDrop f H := by
  rintro ⟨S,g,hp,hg,hg',he,hd,h⟩
  rcases h with h|h
  · exact (hs.expands hr hH hg hg' hp he h ha).not_ge hd
  have hh := (height_pos _).trans_le hH
  have hcost : 2*g*(64*H^3 + H + 1) ≤ 132*H^4 := by
    have h₁ : H ≤ H^3 := by simpa using Nat.pow_le_pow_right hh (by decide : 1 ≤ 3)
    apply (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hg')
      (show 64*H^3+H+1 ≤ 66*H^3 by omega)).trans
    exact Nat.le_of_eq (by ring)
  obtain ⟨w,hw,hz,hu⟩ := hs.small_support hr hH hg hg' hp he hd (hcost.trans ha)
  exact hu.not_ge (h w hw hz)

open scoped Classical in
def flag (U : Finset X) : X → ℝ := fun x => if x ∈ U then 1 else 0

open scoped Classical in
def extendZero (U : Finset X) : (↥U → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun w x := if h : x ∈ U then w ⟨x,h⟩ else 0
  map_add' u v := by ext x; by_cases hx : x ∈ U <;> simp [hx]
  map_smul' a u := by ext x; by_cases hx : x ∈ U <;> simp [hx]

omit [Fintype Y] in
theorem flag_product (f : X → Y → Bool) (U : Finset X) :
    dim (columns f * Submodule.span ℝ {flag U}) ≤ (bitMatrix (strip f U)).rank := by
  classical
  let L := LinearMap.funLeft ℝ ℝ (Subtype.val : ↥U → X)
  have he : (columns f).map L = columns (strip f U) := by
    rw [columns,Submodule.map_span,← Set.range_comp]
    rfl
  have hm : columns f * Submodule.span ℝ {flag U} ≤
      (columns (strip f U)).map (extendZero U) := by
    apply Submodule.mul_le.mpr
    intro w hw z hz
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hz
    refine ⟨a • L w,?_,?_⟩
    · rw [← he]
      exact Submodule.smul_mem _ _ (Submodule.mem_map_of_mem hw)
    funext x
    by_cases hx : x ∈ U
    · change (if h : x ∈ U then a * w (⟨x,h⟩ : ↥U).val else 0) = w x * (a * flag U x)
      simp [hx,flag,mul_comm]
    change (if h : x ∈ U then a * w (⟨x,h⟩ : ↥U).val else 0) = w x * (a * flag U x)
    simp [hx,flag]
  exact (ProductGrowth.mono hm).trans
    ((Submodule.finrank_map_le _ _).trans_eq (dim_columns _))

omit [Fintype Y] in
theorem seed_of_thin {U : Finset X} (hu : U.Nonempty) (hr : 2 ≤ (bitMatrix f).rank)
    (hh : 3 ≤ H) (hm : Fintype.card X ≤ 2^H * U.card)
    (ht : Thin f (((bitMatrix f).rank+1)/2) U) : SeedDrop f H := by
  classical
  let S := Submodule.span ℝ {flag U}
  have hn : flag U ≠ 0 := by
    obtain ⟨x,hx⟩ := hu
    intro h
    have he := congrFun h x
    simp [flag,hx] at he
  have he : dim S = 1 := finrank_span_singleton hn
  refine ⟨S,3,by omega,by decide,hh,Encoded.of_dim (by omega),?_,Or.inr ?_⟩
  · have hd : dim (columns f * S) ≤ ((bitMatrix f).rank+1)/2 :=
      (flag_product f U).trans ht
    unfold Deficit
    rw [he,mul_one]
    omega
  intro w hw hw'
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
  have ha : a ≠ 0 := fun h => hw' (by rw [h,zero_smul])
  have he' : U ⊆ supp (a • flag U) := by
    intro x hx
    rw [mem_supp]
    simp [flag,hx,ha]
  rw [Nat.mul_comm]
  exact hm.trans (Nat.mul_le_mul_left _ (card_le_card he'))

omit [Fintype Y] in
theorem seed_of_library [Nonempty X] (hr : 2 ≤ (bitMatrix f).rank)
    (hh : 3 ≤ H) (hb : h ≤ H)
    (ht : Library (Thin f (((bitMatrix f).rank+1)/2)) univ (2^h)) :
    SeedDrop f H := by
  obtain ⟨U,hu,hm⟩ := ht.big univ_nonempty
  rw [card_univ] at hm
  have hpos := Nat.pos_of_mul_pos_left ((Fintype.card_pos (α := X)).trans_le hm)
  exact seed_of_thin (card_pos.mp hpos) hr hh
    (hm.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hb))) hu

end LogRank
