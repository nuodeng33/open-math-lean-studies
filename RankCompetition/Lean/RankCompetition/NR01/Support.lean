module

public import RankCompetition.NR01.Upper
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Combinatorics.SetFamily.LYM

/-! The two adjacent zeros and the support antichain. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
namespace RankCompetition.NR01
variable {n r : ℕ}

/-- Column `j` is incident with the side in row `i`. -/
def incident (i j : Fin n) : Prop :=
  i.val = j.val ∨ i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)

theorem zero_iff (hn : 3 ≤ n) (i j : Fin n) : slack n i j = 0 ↔ incident i j := by
  unfold slack entry incident
  push_cast
  rw [sub_eq_zero, cos_eq_cos_iff]
  have ht := full_turn (by omega : 0 < n)
  have hp := positive_step (by omega : 0 < n)
  constructor
  · rintro ⟨k,h⟩
    have gg : ((i.val:ℝ) - j.val = k * (n:ℝ)) ∨ ((i.val:ℝ)+1 - j.val = k * (n:ℝ)) := by
      rw [← ht] at h
      rcases h with h|h
      · left
        apply mul_right_cancel₀ hp.ne'
        linarith
      · right
        apply mul_right_cancel₀ hp.ne'
        linarith
    have gi : ((i.val:ℤ)-j.val = k * (n:ℤ)) ∨ ((i.val:ℤ)+1-j.val = k * (n:ℤ)) := by
      exact_mod_cast gg
    rcases lt_trichotomy k 0 with hk|hk|hk
    · have hh := mul_le_mul_of_nonneg_right (show k ≤ -1 by omega) (Int.natCast_nonneg n)
      omega
    · subst k
      simp only [zero_mul] at gi
      omega
    · have hh := mul_le_mul_of_nonneg_right (show 1 ≤ k by omega) (Int.natCast_nonneg n)
      omega
  · rintro (e|e|⟨e,f⟩)
    · use 0
      left
      rw [e]; push_cast; ring
    · use 0
      right
      rw [←e]; push_cast; ring
    · use 1
      right
      have he : (i.val:ℝ)+1=n := by exact_mod_cast e
      rw [←ht, ←he, f]; push_cast; ring

theorem off_positive (hn : 3 ≤ n) {i j : Fin n} (h : ¬incident i j) :
    0 < slack n i j :=
  lt_of_le_of_ne ((upper n hn).nonneg i j) (Ne.symm (mt (zero_iff hn i j).mp h))

theorem sepRow (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    ∃ x, 0 < slack n x i ∧ slack n x j = 0 := by
  have hv : i.val ≠ j.val := Fin.val_ne_of_ne hij
  by_cases e : incident j i
  · let x : Fin n := if j.val = 0 then ⟨n-1, by omega⟩ else ⟨j.val-1, by omega⟩
    refine ⟨x, off_positive hn ?_, (zero_iff hn x j).mpr ?_⟩ <;>
      unfold incident at * <;> unfold x <;> split <;> simp only <;> omega
  · exact ⟨j,off_positive hn e, (zero_iff hn j j).mpr (Or.inl rfl)⟩

def colSupp {I J : Type*} (v : I → J → ℝ) [Fintype I] (j : J) : Finset I :=
  Finset.univ.filter (fun k => v k j ≠ 0)

theorem support_separation (hn : 3 ≤ n) {u : Fin n → Fin r → ℝ} {v : Fin r → Fin n → ℝ}
    (hu : ∀ i k, 0 ≤ u i k) (hv : ∀ k j, 0 ≤ v k j)
    (he : ∀ i j, slack n i j = ∑ k, u i k * v k j) {i j : Fin n}
    (hs : colSupp v i ⊆ colSupp v j) : i = j := by
  by_contra hij
  obtain ⟨x,hpos,hzero⟩ := sepRow hn hij
  rw [he] at hzero hpos
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => mul_nonneg (hu x k) (hv k j))).mp hzero
  apply hpos.ne'
  refine Finset.sum_eq_zero fun k hk => ?_
  by_cases h : v k i = 0
  · exact mul_eq_zero_of_right _ h
  have hj : v k j ≠ 0 := (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨hk,h⟩))).2
  exact mul_eq_zero_of_left ((mul_eq_zero.mp (hz k hk)).resolve_right hj) _

theorem Factors.sperner (hn : 3 ≤ n) (h : Factors (slack n) r) :
    n ≤ r.choose (r/2) := by
  classical
  obtain ⟨u,v,hu,hv,he⟩ := h
  have hle := @support_separation _ _ hn u v hu hv he
  have hinj : Function.Injective (colSupp v) := fun _ _ e => hle (by rw [e])
  have ha : IsAntichain (· ⊆ ·) (↑(Finset.univ.image (colSupp v)) : Set (Finset (Fin r))) := by
    intro a ha b hb ne sub
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact ne (congrArg (colSupp v) (hle sub))
  simpa only [Finset.card_image_of_injective _ hinj,Finset.card_univ,Fintype.card_fin] using
    ha.sperner

end RankCompetition.NR01
