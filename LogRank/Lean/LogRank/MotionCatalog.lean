module

public import LogRank.MotionHeavy

/-! A common list contains a coarsening of every small-index subgroup that retains the specified frequencies. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}

omit [AddCommGroup G] [Fintype G] [Fintype I] in
theorem representatives (A : Finset (G → ℝ)) (χ : I → G → ℝ)
    (h : ∀ a ∈ A, a ∈ Set.range χ) :
    ∃ C : Finset I, C.card ≤ A.card ∧ ∀ i, χ i ∈ A → ∃ j ∈ C, χ j = χ i := by
  choose t ht using fun a : A => h a a.property
  refine ⟨univ.image t,card_image_le.trans (by simp),fun i hi => ?_⟩
  exact ⟨_,mem_image_of_mem _ (mem_univ (⟨χ i,hi⟩ : A)),ht _⟩

def catalog (hχ : Signs χ) (C : Finset I) : ℕ → Finset (AddSubgroup G)
  | 0 => {⊤}
  | k+1 => let D := catalog hχ C k
           D ∪ C.biUnion (fun i => D.image (fun K => cut hχ K i))

omit [Fintype G] in
theorem catalog_card (hχ : Signs χ) (C : Finset I) (k : ℕ) :
    (catalog hχ C k).card ≤ (C.card+1)^k := by
  induction k with
  | zero => simp [catalog]
  | succ k ih =>
    rw [catalog,pow_succ']
    apply (card_union_le _ _).trans
    apply (Nat.add_le_add ih (card_biUnion_le_card_mul C _ _ (fun _ _ =>
      card_image_le.trans ih))).trans
    rw [Nat.add_mul,one_mul,add_comm]

theorem points_le (hk : H ≤ K) : (points H).card ≤ (points K).card :=
  card_le_card fun _ h => mem_points.mpr (hk (mem_points.mp h))

theorem coarser (hG : Spread.Binary G) (hχ : Signs χ) (C : Finset I)
    (he : (points K).card ≤ 2^e * (points H).card)
    (hk : H ≤ K) (hc : K ∈ catalog hχ C k) :
    ∃ V ∈ catalog hχ C (k+e), H ≤ V ∧ ∀ i ∈ C, trivialOn χ H i → trivialOn χ V i := by
  have grow {n} {U} (hu : U ∈ catalog hχ C n) : U ∈ catalog hχ C (n+1) := by
    rw [catalog]
    exact mem_union_left _ hu
  induction e generalizing k K with
  | zero =>
    rw [pow_zero,one_mul] at he
    refine ⟨K,hc,hk,fun i _ hi => ?_⟩
    by_contra hn
    have hh : H ≤ cut hχ K i := fun x hx => ⟨hk hx,hi x hx⟩
    have := points_le hh
    have := half hG hχ hn
    have := (has_zero H).card_pos
    omega
  | succ e ih =>
    by_cases h : ∀ i ∈ C, trivialOn χ H i → trivialOn χ K i
    · refine ⟨K,?_,hk,h⟩
      apply grow
      clear ih he
      induction e with
      | zero => exact hc
      | succ e h' => exact grow h'
    push Not at h
    obtain ⟨i,hi,hv,hn⟩ := h
    have hsub : H ≤ cut hχ K i := fun x hx => ⟨hk hx,hv x hx⟩
    rw [half hG hχ hn,pow_succ',mul_assoc] at he
    have hh : cut hχ K i ∈ catalog hχ C (k+1) := by
      rw [catalog]
      exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ hc⟩)
    rw [show k+(e+1) = k+1+e by omega]
    exact ih (Nat.le_of_mul_le_mul_left he (by decide)) hsub hh

end LogRank.Motion
