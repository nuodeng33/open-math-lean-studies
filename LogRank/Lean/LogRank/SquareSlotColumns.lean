module

public import LogRank.SquareSlotRotation

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

open scoped Classical

variable {I Z X : Type} [Fintype Z] {d k n : ℕ}

def indices (S : Finset I) : Fin S.card ↪ I :=
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  e.toEmbedding.trans (Function.Embedding.subtype (· ∈ S))

theorem indices_mem (S : Finset I) (i : Fin S.card) : indices S i ∈ S :=
  ((Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm i).property

theorem restrict_tapes (S : Finset I) (y : Tape I n) (hy : confined S y) :
    ∃ z : Tape (Fin S.card) n, indices S ∘ z = y := by
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  refine ⟨fun j => e ⟨y j,hy j⟩,?_⟩
  funext j
  change (e.symm (e ⟨y j,hy j⟩)).val = y j
  rw [symm_apply_apply]

theorem restrict_read (U : Op Z d) (q : Key Z d → ℝ) (n : ℕ) (S : Finset (Key Z d)) :
    (∑ y, if confined S y then read U q n y ^ 2 else 0) =
      en (read (U.submatrix id (indices S)) q n) := by
  rw [en_sum]
  symm
  refine Fintype.sum_of_injective (fun z => indices S ∘ z) ?_ _ _ ?_ ?_
  · intro z w he
    funext i
    exact (indices S).injective (congrFun he i)
  · intro y hy
    rw [ite_eq_right (mt (restrict_tapes S y) hy)]
  intro z
  rw [ite_eq_left (show confined S (indices S ∘ z) from fun j => indices_mem S (z j))]
  rfl

/-- It suffices to test orthonormal lists of columns. The bound is linear
in the list size on the squared norm scale. -/
def ColumnMeasured (z : X → Z → ℝ) (x : X) (q : Key Z d → ℝ) (k : ℕ) (ε : ℝ) : Prop :=
  ∀ s, 1 ≤ s → s ≤ k → ∀ m, 1 ≤ m → m ≤ Fintype.card (Key Z d) →
    ∀ H : Matrix (Key Z d) (Fin m) ℝ, Hᵀ*H = 1 →
      (∀ i, H.col i ∈ positive z x) →
      en (read H q (s+s)) ≤ ε^2 * m

variable {z : X → Z → ℝ} {x : X} {q : Key Z d → ℝ} {ε : ℝ}

theorem ColumnMeasured.restrict (h : ColumnMeasured z x q k ε) {s : ℕ}
    (hs : 1 ≤ s) (hsk : s ≤ k) {U : Op Z d} (hu : Uᵀ*U = 1)
    (S : Finset (Key Z d)) (hS : ∀ i ∈ S, F z x *ᵥ U.col i = U.col i) :
    (∑ y, if confined S y then read U q (s+s) y ^ 2 else 0) ≤ ε^2 * S.card := by
  rcases S.eq_empty_or_nonempty with he|he
  · have hn (y : Tape (Key Z d) (s+s)) : ¬confined S y := by
      intro hc
      have hi := hc ⟨0,by omega⟩
      simp [he] at hi
    simp only [hn,ite_false,sum_const_zero]
    positivity
  rw [restrict_read]
  refine h _ hs hsk _ (card_pos.mpr he) (card_le_univ _) _ (frame_columns hu _) ?_
  intro i
  rw [← F_range]
  exact ⟨U.col (indices S i),hS _ (indices_mem S i)⟩

theorem ColumnMeasured.energy (h : ColumnMeasured z x q k ε) {s : ℕ}
    (hs : 1 ≤ s) (hsk : s ≤ k) {H : Op Z d} (hh : Moment.Contractive H)
    (hp : F z x * H = H) :
    en (read H q (s+s)) ≤ ε^2 * Angle.mass H := by
  obtain ⟨U,u,hu,h₀,h₁,he,hm,hp'⟩ := rotate hh hp
  rw [weighted_energy he,← hm]
  exact layer_bound (s+s) (by omega) (active u) (fun y => read U q (s+s) y ^ 2)
    (fun _ => sq_nonneg _) (ε^2)
    (fun S hS => h.restrict hs hsk hu S (fun i hi => hp' i (hS hi)))
    u h₀ (Subset.refl _) _ (tape_weight h₀ h₁) _ le_rfl

theorem ColumnMeasured.monitored (h : ColumnMeasured z x q k ε) :
    Monitored z x q k ε := by
  intro s hs hsk H hh hp
  have he : F z x * H = H := by
    ext i j
    obtain ⟨ha,hb⟩ := (mem_positive z x).mp (hp j)
    exact congrFun (F_fix z x ha hb) i
  exact (h.energy hs hsk hh he).trans (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left zero_le_one) (sq_nonneg _))

end LogRank.Square
