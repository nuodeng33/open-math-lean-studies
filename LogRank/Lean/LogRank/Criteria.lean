module

public import LogRank.Growth
public import LogRank.Halving
public import LogRank.MenuStable

/-!
Uniform criteria. The cover quantifier is over both colors of each input.
For the rank factorization criterion it suffices to bound just the true matrix,
since the same theorem can then be applied to the complement.
-/

@[expose] public section
set_option autoImplicit false

namespace LogRank
open LogRankConjecture PolygonXC

variable {X Y : Type} {f : X → Y → Bool} {d e : ℕ}

theorem Computes.weaken (h : Computes f d) (he : d ≤ e) : Computes f e := by
  obtain ⟨P, hp, hd⟩ := h
  exact ⟨P, hp, hd.trans he⟩

theorem Covers.mono {b : Bool} (h : Covers f b d) (he : d ≤ e) : Covers f b e := by
  obtain ⟨A, B, h⟩ := h
  let j := Fin.castLEEmb he
  refine ⟨fun i => {x | ∃ l, j l = i ∧ x ∈ A l},
    fun i => {y | ∃ l, j l = i ∧ y ∈ B l}, fun x y => (h x y).trans ?_⟩
  constructor
  · rintro ⟨i, hi, hj⟩
    exact ⟨j i, ⟨i, rfl, hi⟩, i, rfl, hj⟩
  rintro ⟨i, ⟨l, rfl, hl⟩, m, hm, hy⟩
  exact ⟨l, hl, j.injective hm ▸ hy⟩

theorem rank_sub [Fintype X] [Fintype Y] (A B : Matrix X Y ℝ) :
    (A - B).rank ≤ A.rank + B.rank := by
  let S := Submodule.span ℝ (Set.range A.col)
  let T := Submodule.span ℝ (Set.range B.col)
  have h : Submodule.span ℝ (Set.range (A - B).col) ≤ S ⊔ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨y, rfl⟩
    have ha : A.col y ∈ S := Submodule.subset_span (Set.mem_range_self y)
    have hb : B.col y ∈ T := Submodule.subset_span (Set.mem_range_self y)
    exact Submodule.sub_mem _ (Submodule.mem_sup_left ha) (Submodule.mem_sup_right hb)
  rw [← Matrix.finrank_span_range_col, ← Matrix.finrank_span_range_col,
    ← Matrix.finrank_span_range_col]
  exact (Submodule.finrank_mono h).trans ((Nat.le_add_right _ _).trans
    (Submodule.finrank_sup_add_finrank_inf_eq S T).le)

theorem color_rank_le [Fintype X] [Fintype Y] (f : X → Y → Bool) (b : Bool) :
    (colorMatrix f b).rank ≤ (bitMatrix f).rank + 1 := by
  cases b with
  | true => exact Nat.le_succ _
  | false =>
    let J := Matrix.vecMulVec (fun _ : X => (1 : ℝ)) (fun _ : Y => 1)
    have eq : colorMatrix f false = J - bitMatrix f := by
      ext x y
      cases h : f x y <;> simp [J, Matrix.vecMulVec, h]
    rw [eq, Nat.add_comm]
    exact (rank_sub J (bitMatrix f)).trans
      (Nat.add_le_add_right (Matrix.rank_vecMulVec_le _ _) _)

def PolyCovers : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool) (b : Bool),
    Covers f b (2 ^ (A * height (bitMatrix f).rank ^ p))

def PolyMenus : Prop :=
  ∃ A p : ℕ, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool) (b : Bool),
    MenuBound f b (2 ^ (A * height (bitMatrix f).rank ^ p))

def PolyWidth : Prop :=
  ∃ A p : ℕ, ∀ (r : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (bitMatrix f).rank ≤ r → Width (bitMatrix f) (2 ^ (A * height r ^ p))

theorem computes_of_two {u v : ℕ}
    (h₀ : Covers f false (2 ^ u)) (h₁ : Covers f true (2 ^ v)) :
    Computes f ((v + 1 + (v + 1)) * (u + 1)) :=
  computes_of_covers h₀ h₁ (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))
    (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))

theorem claim_iff_covers : Claim ↔ PolyCovers := by
  rw [claim_iff_polyCost]
  constructor
  · rintro ⟨A, p, h⟩
    exact ⟨A, p, fun X Y _ _ f b => (h X Y f).covers b⟩
  · rintro ⟨A, p, h⟩
    refine ⟨(A+1+(A+1))*(A+1), p+p, fun X Y _ _ f => ?_⟩
    apply (computes_of_two (h X Y f false) (h X Y f true)).weaken
    let a := height (bitMatrix f).rank
    have h1 : 1 ≤ a ^ p := one_le_pow₀ (height_pos _)
    have h2 : A * a ^ p + 1 ≤ (A + 1) * a ^ p := by rw [Nat.add_mul, one_mul]; omega
    refine (Nat.mul_le_mul (Nat.add_le_add h2 h2) h2).trans ?_
    rw [pow_add]
    change _ ≤ _ * (a ^ p * a ^ p)
    exact le_of_eq (by ring)

theorem claim_iff_menus : Claim ↔ PolyMenus := by
  rw [claim_iff_covers]
  constructor
  · rintro ⟨A, p, h⟩
    exact ⟨A, p, fun X Y _ _ f b =>
      (covers_iff_menu f b (Nat.two_pow_pos _)).mp (h X Y f b)⟩
  · rintro ⟨A, p, h⟩
    exact ⟨A, p, fun X Y _ _ f b =>
      (covers_iff_menu f b (Nat.two_pow_pos _)).mpr (h X Y f b)⟩

theorem claim_iff_width : Claim ↔ PolyWidth := by
  constructor
  · rw [claim_iff_polyCost]
    rintro ⟨A, p, h⟩
    refine ⟨A, p, fun r X Y _ _ f hr => ?_⟩
    exact ((h X Y f).weaken
      (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (height_mono hr) p))).width true
  · rw [claim_iff_covers]
    rintro ⟨A, p, h⟩
    refine ⟨A * 2 ^ p, p, fun X Y _ _ f b => ?_⟩
    let r := (bitMatrix f).rank
    let g := fun x y => decide (f x y = b)
    have hg : bitMatrix g = colorMatrix f b := by ext; simp [g]
    have hsize : (bitMatrix g).rank ≤ r + 1 := by rw [hg]; exact color_rank_le f b
    have hw := h _ _ _ g hsize
    rw [hg] at hw
    have hb : A * height (r+1) ^ p ≤ A * 2 ^ p * height r ^ p := by
      rw [mul_assoc, ← mul_pow]
      have hpos := height_pos r
      have hs := height_succ r
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    exact (width_covers hw).mono (Nat.pow_le_pow_right (by decide) hb)

end LogRank
