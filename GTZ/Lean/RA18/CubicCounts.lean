module

public import RA18.CubicRat
public import RA18.ComplementEnds
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fin.VecNotation

/-! A certificate determines an explicit row count using only its six weights. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Cubic
open Matrix Finset Saturated

variable {A : RatFrame} {w : Fin 6 → ℚ}

def denoms (w : Fin 6 → ℚ) : ℕ := ∏ i, (w i).den
def copies (w : Fin 6 → ℚ) (i : Fin 6) : ℕ :=
  (∏ j ∈ univ.erase i, (w j).den) * (w i).num.toNat

def size (w : Fin 6 → ℚ) : ℕ := ∑ i, copies w i

theorem copies_pos (hw : ∀ i, 0 < w i) (i : Fin 6) : 0 < copies w i := by
  apply Nat.mul_pos (prod_pos fun j _ => (w j).den_pos)
  have := Rat.num_pos.mpr (hw i)
  omega

theorem copies_eq (hw : ∀ i, 0 < w i) (i : Fin 6) :
    (denoms w : ℝ) * (w i:ℝ) = copies w i := by
  have hi : (((w i).num.toNat:ℕ):ℝ) = ((w i).num:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr (hw i).le)
  have hp : (0:ℝ) < (w i).den := by exact_mod_cast (w i).den_pos
  rw [denoms,← prod_erase_mul univ _ (mem_univ i),copies,Nat.cast_mul,Nat.cast_mul,hi,
    Rat.cast_def,mul_assoc,mul_div_cancel₀ _ hp.ne']

theorem size_lt (h : check A w) : size w < denoms w := by
  have ht : (∑ i, (w i:ℝ)) < 1 := by exact_mod_cast h.2.1
  have hd : 0 < denoms w := prod_pos fun i _ => (w i).den_pos
  have hk := mul_lt_mul_of_pos_left ht (Nat.cast_pos.mpr hd : (0:ℝ) < denoms w)
  rw [mul_sum,mul_one] at hk
  simp_rw [copies_eq h.1] at hk
  unfold size
  exact_mod_cast hk

theorem size_lower (hw : ∀ i, 0 < w i) : 6 ≤ size w := by
  have hh := sum_le_sum (s := (univ : Finset (Fin 6)))
    (f := fun _ => 1) (g := copies w) fun i _ => copies_pos hw i
  simpa [size] using hh

theorem from_counts (h : check A w) : ¬ Claim (size w) 3 := by
  intro hc
  let κ := Σ i, Fin (copies w i)
  have hn : Fintype.card κ = size w := by simp [κ,size,Fintype.card_sigma]
  let e : Fin (size w) ≃ κ := (Fintype.equivFinOfCardEq hn).symm
  let f := fun j => (e j).1
  have hf : Function.Surjective f := by
    intro i
    refine ⟨e.symm ⟨i,⟨0,copies_pos h.1 i⟩⟩,?_⟩
    simp [f]
  let C := (realData (A,w)).1
  have hw : witness C (fun i => (w i:ℝ)) := (check_iff (A,w)).mp h
  let B := C.submatrix f id
  have hb : Function.Injective B.mulVec := by
    intro x y hxy
    apply full hw
    funext i
    obtain ⟨j,rfl⟩ := hf i
    exact congrFun hxy j
  obtain ⟨σ,hs,hq⟩ := uniform hc B hb
  have hu : Function.Injective (f ∘ σ) := by
    intro i j hij
    exact hs (congrArg C hij)
  refine no_selection hw ⟨univ.image (f ∘ σ), by
    rw [card_image_of_injective _ hu,card_univ,Fintype.card_fin],fun x => ?_⟩
  rw [sum_image hu.injOn]
  have he : sq (B *ᵥ x) = ∑ i, (copies w i : ℝ) * ((C *ᵥ x) i)^2 := by
    have h₁ : sq (B *ᵥ x) = ∑ a : κ, ((C *ᵥ x) a.1)^2 :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    rw [h₁,Fintype.sum_sigma]
    simp
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (lt_of_lt_of_le
    (by decide : 0 < 6) (size_lower h.1)) : (0:ℝ) < size w)
  refine le_trans ?_ (hq x)
  rw [he,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_assoc,← copies_eq h.1]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (size_lt h).le) (hw.1 i).le


/-- The entire real rank-three question, over all row counts, has a negative answer
precisely if the rational test has a solution. -/
theorem original_rank_three :
    (∃ n : ℕ, 3 < n ∧ ¬ Claim n 3) ↔ ∃ (A : RatFrame) (w : Fin 6 → ℚ), check A w := by
  constructor
  · rintro ⟨n,hn,hh⟩
    apply failure_iff_rat.mp
    exact fun hu => hh (uniform_claim (by decide) hn (Or.inl hu))
  rintro ⟨A,w,hw⟩
  exact ⟨size w,lt_of_lt_of_le (by decide : 3 < 6) (size_lower hw.1),from_counts hw⟩

/-- This also covers arbitrary ambient dimensions of corank three. -/
theorem through_three :
    (∀ n r : ℕ, 1 ≤ r → r < n → min r (n-r) ≤ 3 → Claim n r) ↔
    ∀ (A : RatFrame) (w : Fin 6 → ℚ), ¬ check A w := by
  constructor
  · intro h A w hw
    have hs := size_lower hw.1
    exact from_counts hw (h _ 3 (by decide) (by omega) (by omega))
  intro h n r hr hn hc
  have hu : Weighted 3 := by
    by_contra hb
    obtain ⟨_,_,hp⟩ := failure_iff_rat.mp hb
    exact h _ _ hp
  exact rank_or_corank_three hr hn hc (triple_reduction.mp hu)

end RA18.Weight.Cubic
