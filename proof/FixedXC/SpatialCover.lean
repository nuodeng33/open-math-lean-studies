module

public import FixedXC.SpatialSection
public import FixedXC.Lift
public import PolygonXC.ShareDictionary
public import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Fin

/-!
An exact square-root bound when each valid test is a sum of nonnegative
tests from a bounded collection of three-dimensional quotients. Each
summand may depend on the test, while the quotients are fixed.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace FixedXC.Spatial

open PolygonXC Module
variable {n d a b : ℕ} {J T : Type}

theorem width_add {A B : Fin n → J → ℝ} (ha : Width A a) (hb : Width B b) :
    Width (fun i j ↦ A i j + B i j) (a+b) := by
  obtain ⟨U,hu,hu'⟩ := ha
  obtain ⟨V,hv,hv'⟩ := hb
  let D : Share.Dictionary (Fin n) (Fin a) := ⟨U,hu⟩
  let E : Share.Dictionary (Fin n) (Fin b) := ⟨V,hv⟩
  refine (D.join E).width (by simp) (fun j ↦ ?_)
  have h₁ : D.Represents (fun i ↦ A i j) := hu' j
  have h₂ : E.Represents (fun i ↦ B i j) := hv' j
  exact h₁.join_add h₂

theorem width_sum (s : Finset T) (A : T → Fin n → J → ℝ) (b : ℝ)
    (h : ∀ t, ∃ r : ℕ, (r : ℝ) ≤ b ∧ Width (A t) r) :
    ∃ r : ℕ, (r : ℝ) ≤ s.card * b ∧ Width (fun i j ↦ ∑ t ∈ s, A t i j) r := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, fun _ _ ↦ 0,fun _ _ ↦ le_rfl,
      fun _ ↦ ⟨0,fun _ ↦ le_rfl,fun _ ↦ by simp⟩⟩
  | @insert t s ht ih =>
    obtain ⟨r,hr,hR⟩ := h t
    obtain ⟨k,hk,hK⟩ := ih
    refine ⟨r+k,?_,?_⟩
    · rw [Finset.card_insert_of_notMem ht]
      push_cast
      linarith
    · simp only [Finset.sum_insert ht]
      exact width_add hR hK

/-- The dictionary width grows at most linearly in the number of rank-three summands. -/
theorem rank_sum (hn : 0 < n) (s : Finset T) (A : T → Matrix (Fin n) J ℝ)
    (hpos : ∀ t i j, 0 ≤ A t i j) (hr : ∀ t, (A t).rank ≤ 3) :
    ∃ r : ℕ, (r : ℝ) ≤ s.card * (168 * Real.sqrt n + 5) ∧
      Width (fun i j ↦ ∑ t ∈ s, A t i j) r :=
  width_sum s (fun t ↦ A t) _ (fun t ↦ width_of_rank hn _ (hpos t) (hr t))

variable {E : Type} [AddCommGroup E] [Module ℝ E] [Module.Finite ℝ E]

theorem narrow (hn : 0 < n) (v : Fin n → E) (F : J → E →ₗ[ℝ] ℝ)
    (hnn : ∀ i j, 0 ≤ F j (v i)) (hd : finrank ℝ E ≤ 3) :
    ∃ r : ℕ, (r : ℝ) ≤ 168 * Real.sqrt n + 5 ∧ Width (fun i j ↦ F j (v i)) r := by
  have hdim : finrank ℝ E ≤ finrank ℝ (Row 3) := by simpa [Row] using hd
  obtain ⟨f,hf⟩ := finrank_le_iff_exists_linearMap.mp hdim
  obtain ⟨g,hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  have h (x : E) : g (f x) = x := LinearMap.congr_fun hg x
  have hh (i : Fin n) (j : J) : 0 ≤ ((F j).comp g) ((f ∘ v) i) := by
    simpa only [LinearMap.comp_apply, Function.comp_apply, h] using hnn i j
  simpa only [LinearMap.comp_apply, Function.comp_apply, h] using
    three_width hn (f ∘ v) (fun j ↦ (F j).comp g) hh

theorem quotient_width (hn : 0 < n) (v : Fin n → E) (K : Submodule ℝ E)
    (hd : finrank ℝ (E ⧸ K) ≤ 3) (F : J → E →ₗ[ℝ] ℝ)
    (hK : ∀ j, K ≤ LinearMap.ker (F j)) (hnn : ∀ i j, 0 ≤ F j (v i)) :
    ∃ r : ℕ, (r : ℝ) ≤ 168 * Real.sqrt n + 5 ∧ Width (fun i j ↦ F j (v i)) r :=
  narrow hn (K.mkQ ∘ v) (fun j ↦ K.liftQ (F j) (hK j)) hnn hd

/-- The homogeneous coordinates of the input list. -/
def homogenize (p : Fin n → Point d) (i : Fin n) : Row (d+1) :=
  Fin.cons 1 (fun a ↦ p i a)

/-- The kernel of each family is fixed before the nonnegative test is chosen. -/
def QuotientCover [Fintype T] (p : Fin n → Point d)
    (K : T → Submodule ℝ (Row (d+1))) : Prop :=
  (∀ t, finrank ℝ (Row (d+1) ⧸ K t) ≤ 3) ∧
  ∀ j : Test p, ∃ f : T → Row (d+1) →ₗ[ℝ] ℝ,
    (∀ t, K t ≤ LinearMap.ker (f t)) ∧ (∀ t i, 0 ≤ f t (homogenize p i)) ∧
      ∀ i, testColumn p i j = ∑ t, f t (homogenize p i)

/-- In particular k fixed affine centres of dimension at least d−3 suffice if
every valid test splits into nonnegative tests vanishing on those centres. -/
theorem cover_bound [Fintype T] (hn : 0 < n) (p : Fin n → Point d)
    (K : T → Submodule ℝ (Row (d+1))) (h : QuotientCover p K) :
    ∃ r : ℕ, (r : ℝ) ≤ Fintype.card T * (168 * Real.sqrt n + 5) ∧
      FixedXC.HasExtendedFormulation (convexHull ℝ (Set.range p)) r := by
  obtain ⟨hd,h⟩ := h
  choose f hf hg he using h
  let M (t : T) (i : Fin n) (j : Test p) := f j t (homogenize p i)
  have hw (t : T) : ∃ r : ℕ, (r : ℝ) ≤ 168 * Real.sqrt n + 5 ∧ Width (M t) r :=
    quotient_width hn (homogenize p) (K t) (hd t)
      (fun j ↦ f j t) (fun j ↦ hf j t) (fun i j ↦ hg j t i)
  obtain ⟨r,hr,hw⟩ := width_sum Finset.univ M _ hw
  rw [Finset.card_univ] at hr
  have hh : (fun i j ↦ ∑ t, M t i j) = testColumn p := funext fun i ↦
    funext fun j ↦ (he j i).symm
  rw [hh] at hw
  exact ⟨r,hr,formulation_of_test_width hn p hw⟩

end FixedXC.Spatial
