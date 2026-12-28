module

public import LogRank.BitProducts
public import LogRank.LocalMaskCriterion

/-! A hard table forces two-sided dimension growth for arbitrary
sequences of pools. Only the terminal dimension has to be bounded. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


variable {S : ℕ → Finset Y}

def Expands (u : ℕ) (f : X → Y → Bool) : Prop :=
  ∀ (S : ℕ → Finset Y) (k m : ℕ), (∀ j < m, Fintype.card Y ≤ k*(S j).card) →
    finrank ℝ (products f S m) ≤ 2^u →
    (2^u - m*k) * (u^2)^m ≤ 2^u * finrank ℝ (products f S m)

theorem expands_of_failure (hu : 0 < u) (hf : ¬Rich u f) :
    Expands u f := by
  intro S k m hk hd
  apply lifted_dimension hu hf product_one hk (fun _ _ => product_splits)
  exact fun _ hj => (Submodule.finrank_mono (products_mono hj)).trans hd

omit [Fintype X] in
theorem Expands.lower (he : Expands u f)
    (hk : ∀ j < m, Fintype.card Y ≤ k*(S j).card) (ht : 2 * (m*k) ≤ 2^u) :
    min (2*2^u) ((u^2)^m) ≤ 2 * finrank ℝ (products f S m) := by
  by_cases h : finrank ℝ (products f S m) ≤ 2^u
  · apply le_trans (min_le_right _ _)
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^u)
    calc
      _ ≤ 2 * (2^u - m*k) * (u^2)^m := Nat.mul_le_mul_right _ (by omega)
      _ = 2 * ((2^u - m*k) * (u^2)^m) := Nat.mul_assoc ..
      _ ≤ 2 * (2^u * finrank ℝ (products f S m)) := Nat.mul_le_mul_left _ (he S k m hk h)
      _ = _ := by ring
  exact (min_le_left _ _).trans (Nat.mul_le_mul_left 2 (le_of_not_ge h))

theorem two_sided_growth (h : ¬Claim) {A p : ℕ} (ha : 32 ≤ A) (hp : 0 < p) :
    ∃ (r : ℕ) (f : Fin (2^screen (A*height r^p)) → Fin (2^screen (A*height r^p)) → Bool),
    (bitMatrix f).rank ≤ r ∧
    Expands (A*height r^p) f ∧ Expands (A*height r^p) (Function.swap f) := by
  obtain ⟨r,f,hr,hf,hg⟩ := no_claim h ha hp
  have hu : 0 < A*height r^p := by
    have := height_pos r
    have : 0 < A := by omega
    positivity
  exact ⟨_,f,hr,expands_of_failure hu hf,expands_of_failure hu hg⟩

theorem product_lists_protocol (hu : 32 ≤ u) (hr : height (bitMatrix f).rank ≤ u)
    (h : ∀ (l : Fin (2^screen u) → X) (r : Fin (2^screen u) → Y),
      let g := fun i j => f (l i) (r j)
      ¬(Expands u g ∧ Expands u (Function.swap g))) : Computes f (2^21*u^7) := by
  apply rich_lists_protocol hu hr
  intro l r
  have hu' : 0 < u := by omega
  apply or_iff_not_imp_left.mpr
  intro hn
  by_contra hn'
  exact h l r ⟨expands_of_failure hu' hn,expands_of_failure hu' hn'⟩

end LogRank.Angle
