module

public import LogRank.TallySharp
public import LogRank.MenuStable

/-! An exact, observation-stable strategy threshold on maximally expensive low-rank squares. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tally

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


open StructureCompetition
variable {F : Fin (2^n) → Fin (2^n) → Bool}

/-- The rank of this same matrix is the precise transition point in
every admissible observation of its legal one-rectangles. -/
def StableThreshold (F : Fin (2^n) → Fin (2^n) → Bool) (r : ℕ) :=
  ∀ {I : Type} [Finite I] [Nonempty I] {S : I → Set ℝ} {K : Set ℝ} {δ : ℝ},
    MenuObservation F true S K δ → ∀ k, 0 < k →
    (r ≤ k → W S K k ≤ 2*δ) ∧
    (k < r → 1-2*δ ≤ W S K k ∧ 1-4*δ ≤ W S K k - W_inf S K ∧ 1-4*δ ≤ Gamma S K) ∧
    (δ < 1/4 → (W S K k ≤ 1/2 ↔ r ≤ k))

theorem Exhibit.stable (e : Exhibit F r) : StableThreshold F r := by
  intro I _ _ S K δ h k hk
  exact ⟨fun hr => h.encode hk ((e.one k).mpr hr),
    fun hl => h.gap hk (fun hc => hl.not_ge ((e.one k).mp hc)),
    fun hd => (h.half hk hd).symm.trans (e.one k)⟩

theorem Exhibit.upper (e : Exhibit F r) : n+1 ≤ (height r+2)*height r+2 := by
  have hm : Covers F true (2^height r) := (e.one _).mpr (lt_two_height _).le
  have hh := (Panels.one_cover hm).cost_le
  rw [e.depth,← matrix_eq,e.rank] at hh
  exact hh

theorem ceiling_le (hn : 0 < n) : height (2^ceiling n) ≤ 2^22*n.sqrt := by
  rw [height,Nat.log_pow (by decide)]
  have := Nat.sqrt_pos.mpr hn
  unfold ceiling blockSize
  omega

/-- Maximum cost at every positive input length with a tight quadratic
order in the actual rank bit length and a stable threshold at the rank. -/
theorem quadratic (hn : 0 < n) :
    ∃ F : Fin (2^n) → Fin (2^n) → Bool,
      let r := (commMatrix F).rank
      Exhibit F r ∧ StableThreshold F r ∧
        height r ^ 2 ≤ 2^44*n ∧ n+1 ≤ (height r+2)*height r+2 := by
  obtain ⟨F,e⟩ := within hn
  refine ⟨F,?_⟩
  dsimp only
  rw [e.rank]
  refine ⟨e,e.stable,?_,e.upper⟩
  have hu := (height_mono (min_le_left (2^ceiling n) (2^n))).trans (ceiling_le hn)
  apply (Nat.pow_le_pow_left hu 2).trans
  rw [mul_pow,← pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.sqrt_le' n)

/-- A failed observed budget for just one color forces an actual
maximum-depth restriction retaining all the available rank. -/
theorem from_observation [Fintype X] [Fintype Y] {f : X → Y → Bool} {a : Bool}
    [Finite I] [Nonempty I] {S : I → Set ℝ} {K : Set ℝ} {δ : ℝ}
    (h : MenuObservation f a S K δ) (hn : 0 < n)
    (he : 2*δ < W S K (2^(4*n+6))) :
    ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      (commMatrix (fun i j => f (l i) (e j))).rank = min (2^n) (commMatrix f).rank ∧
      detCommComplexity (fun i j => f (l i) (e j)) = n+1 :=
  witness hn (a := a) (fun hc => he.not_ge (h.encode (Nat.two_pow_pos _) hc))

end LogRank.Tally
