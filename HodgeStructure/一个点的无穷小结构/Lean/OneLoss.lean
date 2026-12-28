import MixedTest
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Powerset

/-!
# One scalar loss and a family of distinct infinitesimal systems

A complex is supplied by its faces on a fixed finite vertex set.
We compare admissible substitutions on **the same labelled inputs**.
-/

namespace MixedTest

set_option autoImplicit false

variable {K B ι : Type} [Field K] [CommRing B]

/-- A family of allowed sets. In the main application it is a simplicial complex. -/
def Down (D : Set (Finset ι)) : Prop :=
  ∀ ⦃S T : Finset ι⦄, S ⊆ T → T ∈ D → S ∈ D

/-- The substitutions satisfying the square equations and the nonface equations. -/
def Fits (D : Set (Finset ι)) (x : ι → B) : Prop :=
  (∀ i, x i * x i = 0) ∧ ∀ S ∉ D, (∏ i ∈ S, x i) = 0

open scoped Classical

def Reaches (B : Type) [CommRing B] (n : ℕ) : Prop :=
  ∃ x : Fin n → B, (∀ i, x i * x i = 0) ∧ (∏ i, x i) ≠ 0

lemma reached_by {x : ι → B} (S : Finset ι) (hsq : ∀ i, x i * x i = 0)
    (hnz : (∏ i ∈ S, x i) ≠ 0) : Reaches B S.card := by
  let v := fun i : Fin S.card => x (S.equivFin.symm i)
  have he : (∏ i, v i) = ∏ i ∈ S, x i := by
    rw [← Finset.prod_coe_sort S x]
    exact Fintype.prod_equiv S.equivFin.symm v _ (fun _ => rfl)
  exact ⟨v, fun _ => hsq _, he ▸ hnz⟩

lemma restricted_witness {D : Set (Finset ι)} (hd : Down D) {S : Finset ι}
    (hs : S ∈ D) (h : Reaches B S.card) :
    ∃ x : ι → B, Fits D x ∧ (∏ i ∈ S, x i) ≠ 0 ∧ (∀ i ∉ S, x i = 0) := by
  obtain ⟨u, sq, nz⟩ := h
  let x : ι → B := fun i => if h : i ∈ S then u (S.equivFin ⟨i,h⟩) else 0
  have outside : ∀ i ∉ S, x i = 0 := fun i hi => by simp only [x, dite_eq_right hi]
  refine ⟨x, ⟨?_, ?_⟩, ?_, outside⟩
  · intro i
    by_cases hi : i ∈ S
    · simpa only [x, dite_eq_left hi] using sq (S.equivFin ⟨i,hi⟩)
    · rw [outside i hi, zero_mul]
  · intro T ht
    have hts : ¬T ⊆ S := fun h => ht (hd h hs)
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hts
    exact Finset.prod_eq_zero hi (outside i hi')
  · rw [← Finset.prod_coe_sort S x]
    have hu : (∏ i : S, x i) = ∏ i, u i :=
      Fintype.prod_equiv S.equivFin _ _ (fun i => by simp only [x, dite_eq_left i.property])
    exact hu.symm ▸ nz

/-- Directed test: succeeds on D and fails on E. -/
def separationCosts (K : Type) [Field K] (D E : Set (Finset ι)) : Set ℕ :=
  {d | ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A),
    Module.Finite K A ∧ Module.finrank K A = d ∧ SplitLocal K A ∧
    ∃ x : ι → A, Fits D x ∧ ¬Fits E x}

lemma surviving_face_lower [Algebra K B] [Module.Finite K B]
    {x : ι → B} (S : Finset ι) (hsq : ∀ i, x i * x i = 0)
    (hnz : (∏ i ∈ S, x i) ≠ 0) :
    2 ^ S.card ≤ Module.finrank K B := by
  obtain ⟨u, sq, nz⟩ := reached_by S hsq hnz
  exact nonzero_product_lower u sq nz

lemma separation_upper {D E : Set (Finset ι)} (hd : Down D)
    (K : Type) [Field K] (S : Finset ι) (hs : S ∈ D) (he : S ∉ E) :
    2 ^ S.card ∈ separationCosts K D E := by
  obtain ⟨A, cr, alg, fin, dim, loc, u, sq, nz⟩ := (local_exact K S.card).1
  have reachable : Reaches A S.card := ⟨u, sq, nz⟩
  obtain ⟨x, hx, survives, _⟩ := restricted_witness hd hs reachable
  exact ⟨A, cr, alg, fin, dim, loc, x, hx, fun h => survives (h.2 S he)⟩

theorem separation_exact {D E : Set (Finset ι)} (hd : Down D)
    (K : Type) [Field K] (S : Finset ι) (hs : S ∈ D) (he : S ∉ E)
    (minim : ∀ T ∈ D, T ∉ E → S.card ≤ T.card) :
    IsLeast (separationCosts K D E) (2 ^ S.card) := by
  refine ⟨separation_upper hd K S hs he, ?_⟩
  rintro d ⟨A, cr, alg, fin, dim, _, x, hD, hE⟩
  rw [← dim]
  by_contra h
  apply hE
  refine ⟨hD.1, ?_⟩
  intro T ht
  by_contra hn
  have htd : T ∈ D := by
    by_contra nt
    exact hn (hD.2 T nt)
  exact h ((Nat.pow_le_pow_right (by decide : 2 > 0) (minim T htd ht)).trans
    (surviving_face_lower T hD.1 hn))

/-- By convention all sets of size at most one are faces. -/
def Vertices (D : Set (Finset ι)) : Prop := ∀ S : Finset ι, S.card ≤ 1 → S ∈ D

/-- Split a squarefree monomial into two nonempty factors. -/
noncomputable def splitTerm (S : Finset ι) (x : ι → B) : B × B :=
  if h : 1 < S.card then
    let a := (Finset.one_lt_card.mp h).choose
    (x a, ∏ i ∈ S.erase a, x i)
  else (0, 0)

lemma split_product (x : ι → B) {S : Finset ι} (h : 1 < S.card) :
    (splitTerm S x).1 * (splitTerm S x).2 = ∏ i ∈ S, x i := by
  simp only [splitTerm, dite_eq_left h]
  exact Finset.mul_prod_erase S x (Finset.one_lt_card.mp h).choose_spec.1

lemma split_squares (x : ι → B) (hs : ∀ i, x i * x i = 0) (S : Finset ι) :
    (splitTerm S x).1 ^ 2 = 0 ∧ (splitTerm S x).2 ^ 2 = 0 := by
  by_cases h : 1 < S.card
  · let a := (Finset.one_lt_card.mp h).choose
    obtain ⟨b, hb, ab⟩ := (Finset.one_lt_card.mp h).choose_spec.2
    have hbe : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm ab, hb⟩
    simp only [splitTerm, dite_eq_left h]
    refine ⟨by rw [pow_two, hs], ?_⟩
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_zero hbe (by rw [pow_two, hs])
  · simp [splitTerm, h]

/-- The two expressions are polynomial on the parameters, with the face set fixed. -/
noncomputable def channel (D : Set (Finset ι)) (S : Finset ι) (x : ι → B) : B × B :=
  let a := (splitTerm S x).1
  let b := (splitTerm S x).2
  if S ∈ D then (a^2 + b^2, 0) else (a^2 - b^2, 2 * (a * b))

noncomputable def output (D : Set (Finset ι)) (x : ι → B) :
    (ι → B) × (ι → B) × (Finset ι → B × B) :=
  (fun i => x i ^ 2, fun i => x i ^ 3, fun S => channel D S x)

noncomputable def loss [Fintype ι] (D : Set (Finset ι)) (x : ι → B) : B :=
  (∑ i, (((output D x).1 i)^2 + ((output D x).2.1 i)^2)) +
    ∑ S, (((output D x).2.2 S).1 ^ 2 + ((output D x).2.2 S).2 ^ 2)

theorem output_injective [LinearOrder B] [IsStrictOrderedRing B] (D : Set (Finset ι)) :
    Function.Injective (output (B := B) D) := by
  intro x y he
  funext i
  apply Odd.pow_injective (show Odd 3 by decide)
  exact congrArg (fun p => p.2.1 i) he

lemma channel_norm (D : Set (Finset ι)) (x : ι → B) (S : Finset ι) :
    (channel D S x).1 ^ 2 + (channel D S x).2 ^ 2 =
      ((splitTerm S x).1 ^ 2 + (splitTerm S x).2 ^ 2)^2 := by
  unfold channel
  dsimp only
  split <;> dsimp only <;> ring

theorem same_loss [Fintype ι] (D E : Set (Finset ι)) (x : ι → B) :
    loss D x = loss E x := by
  simp only [loss, output, channel_norm]

theorem output_zero_iff (hu : IsUnit (2 : B)) {D : Set (Finset ι)}
    (hD : Vertices D) (x : ι → B) : output D x = 0 ↔ Fits D x := by
  constructor
  · intro he
    refine ⟨fun i => ?_, fun S hS => ?_⟩
    · have h : x i ^ 2 = 0 := congrArg (fun p => p.1 i) he
      rwa [pow_two] at h
    · have h : (channel D S x).2 = 0 := congrArg (fun p => (p.2.2 S).2) he
      have big : 1 < S.card := lt_of_not_ge (fun hs => hS (hD S hs))
      simp only [channel, ite_eq_right hS, split_product x big, hu.mul_right_eq_zero] at h
      exact h
  · rintro ⟨hsq, hh⟩
    refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) (funext fun S => ?_))
    · change x i ^ 2 = 0
      rw [pow_two, hsq]
    · change x i ^ 3 = 0
      rw [pow_succ, pow_two, hsq, zero_mul]
    · change channel D S x = (0, 0)
      obtain ⟨ha, hb⟩ := split_squares x hsq S
      by_cases h : S ∈ D
      · simp only [channel, ite_eq_left h, ha, hb, add_zero]
      · have big : 1 < S.card := lt_of_not_ge (fun hs => h (hD S hs))
        simp only [channel, ite_eq_right h, ha, hb, sub_zero, split_product x big, hh S h, mul_zero]

theorem two_unit (K B : Type) [Field K] [CharZero K] [CommRing B] [Algebra K B] :
    IsUnit (2 : B) := by
  simpa only [map_ofNat] using (isUnit_iff_ne_zero.mpr (two_ne_zero : (2 : K) ≠ 0)).map
    (algebraMap K B)

def outputCosts (K : Type) [Field K] (D E : Set (Finset ι)) : Set ℕ :=
  {d | ∃ (A : Type) (_ : CommRing A) (_ : Algebra K A),
    Module.Finite K A ∧ Module.finrank K A = d ∧ SplitLocal K A ∧
    ∃ x : ι → A, output D x = 0 ∧ output E x ≠ 0}

/-- Exact dimension to witness a difference with the polynomial channels themselves. -/
theorem output_cost_exact {D E : Set (Finset ι)} (hd : Down D)
    (vd : Vertices D) (ve : Vertices E) (K : Type) [Field K] [CharZero K]
    (S : Finset ι) (hs : S ∈ D) (he : S ∉ E)
    (minim : ∀ T ∈ D, T ∉ E → S.card ≤ T.card) :
    IsLeast (outputCosts K D E) (2 ^ S.card) := by
  have e : outputCosts K D E = separationCosts K D E := by
    ext d
    constructor
    · rintro ⟨A, cr, alg, fin, dim, loc, x, h1, h2⟩
      have hu := two_unit K A
      exact ⟨A, cr, alg, fin, dim, loc, x, (output_zero_iff hu vd x).mp h1,
        fun t => h2 ((output_zero_iff hu ve x).mpr t)⟩
    · rintro ⟨A, cr, alg, fin, dim, loc, x, h1, h2⟩
      have hu := two_unit K A
      exact ⟨A, cr, alg, fin, dim, loc, x, (output_zero_iff hu vd x).mpr h1,
        fun t => h2 ((output_zero_iff hu ve x).mp t)⟩
  rw [e]
  exact separation_exact hd K S hs he minim

open MvPowerSeries

theorem cut_output (K : Type) [Field K] [CharZero K] {σ : Type} (w : σ → ℕ) (N : ℕ)
    {D : Set (Finset ι)} (vd : Vertices D) (x : ι → MvPowerSeries σ K ⧸ cut K w N) :
    output D x = 0 ↔ ∀ i, x i * x i = 0 := by
  classical
  rw [output_zero_iff (two_unit K _) vd]
  refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
  intro T ht
  have big : 1 < T.card := lt_of_not_ge (fun t => ht (vd T t))
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp big
  have hje : j ∈ T.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, hj⟩
  rw [← Finset.mul_prod_erase T x hi, ← Finset.mul_prod_erase _ x hje,
    ← mul_assoc, cut_blind K w N _ _ (h i) (h j), zero_mul]

/-- All positive weighted truncations have the same eligible substitutions,
even when the exact dimension theorem gives a finite separating algebra. -/
theorem cut_output_blind (K : Type) [Field K] [CharZero K] {σ : Type} (w : σ → ℕ)
    (N : ℕ) {D E : Set (Finset ι)} (vd : Vertices D) (ve : Vertices E)
    (x : ι → MvPowerSeries σ K ⧸ cut K w N) :
    output D x = 0 ↔ output E x = 0 := by
  rw [cut_output K w N vd, cut_output K w N ve]

end MixedTest
