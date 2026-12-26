module

public import RankCompetition.NR01.TransferScaleOriginal
public import RankCompetition.NR01.TransferScaleComplex

/-! The real-image alternative yields Boolean conditions
on the original masks at every primitive power. The signs
assigned to the two ends of a label must agree at some
contributing label exactly when the transformed cell is
positive, with the analogous condition for negative cells. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale

variable {n r k : ℕ} {U : Fin n → Fin r → ℝ} {V : Fin r → Fin n → ℝ}

def Signable (P : Pattern n r) (k : ℕ) :=
  ∃ u v : Fin n → Fin r → Bool, ∀ i j, target k i j ≠ 0 →
    ∃ l, P i l j ∧ (u i l = v j l ↔ 0 < target k i j)

lemma row_factor {M : Fin n → Fin n → ℝ}
    (h : ∀ i j a b, M i j * M a b = M i b * M a j) :
    ∃ u v : Fin n → ℝ, ∀ i j, u i * v j = M i j := by
  by_cases hz : ∀ i j, M i j = 0
  · exact ⟨0,0,fun i j => by simp [hz]⟩
  push Not at hz
  obtain ⟨a,b,hn⟩ := hz
  refine ⟨fun i => M i b,fun j => M a j / M a b,fun i j => ?_⟩
  rw [← mul_div_assoc,← h i j a b,mul_div_cancel_right₀ _ hn]

lemma decide_equal {x y z : ℝ} (hp : 0 < z*(x*y)) :
    decide (0 < x) = decide (0 < y) ↔ 0 < z := by
  rcases mul_pos_iff.mp hp with ⟨hz,hh⟩|⟨hz,hh⟩
  · rcases mul_pos_iff.mp hh with ⟨hx,hy⟩|⟨hx,hy⟩
    · simp [hx,hy,hz]
    simp [not_lt.mpr hx.le,not_lt.mpr hy.le,hz]
  rcases mul_neg_iff.mp hh with ⟨hx,hy⟩|⟨hx,hy⟩
  · simp [hx,not_lt.mpr hy.le,not_lt.mpr hz.le]
  simp [not_lt.mpr hx.le,hy,not_lt.mpr hz.le]

theorem Image.signable {X : Fin r → Term n} {Y : Table n r} (h : Image k X Y)
    (he : Matches U V X) (hu : ∀ i l, 0 ≤ U i l) (hv : ∀ l j, 0 ≤ V l j) :
    Signable (mask U V) k := by
  choose u v hf using fun l => row_factor (M := fun i j => Y i l j)
    (fun i j a b => h.rank i l j a b)
  refine ⟨fun i l => decide (0 < u l i),fun j l => decide (0 < v l j),fun i j ht => ?_⟩
  have hh : ∃ l, 0 < target k i j * Y i l j := by
    by_contra! hh
    have hs := sum_nonpos (s := univ) fun l _ => hh l
    rw [← mul_sum,h.total] at hs
    exact (mul_self_pos.mpr ht).not_ge hs
  obtain ⟨l,hl⟩ := hh
  have hy : Y i l j ≠ 0 := (mul_ne_zero_iff.mp hl.ne').2
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp ((h.support i l j).mp hy)
  have ha' : U i l ≠ 0 := mt ((he l).1 i).mpr ha
  have hb' : V l j ≠ 0 := mt ((he l).2 j).mpr hb
  refine ⟨l,mul_pos ((hu i l).lt_of_ne ha'.symm) ((hv l j).lt_of_ne hb'.symm),?_⟩
  rw [← hf l i j] at hl
  exact decide_equal hl

theorem Compatible.signable (h : Compatible U V) (hu : ∀ i l, 0 ≤ U i l)
    (hv : ∀ l j, 0 ≤ V l j) (hk : Nat.Coprime k n) : Signable (mask U V) k := by
  obtain ⟨_,_,hp,_,hh⟩ := h
  obtain ⟨_,hy⟩ := hh k hk
  exact hy.signable hp hu hv

end RankCompetition.NR01.Transfer.Scale
