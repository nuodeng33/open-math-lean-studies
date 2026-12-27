module

public import LogRank.MomentDrop

/-! A finite menu gives a special pair of scores by counting
successful strategies. The reverse implication only uses the
aggregate weighted inequalities and positive rectangle costs. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Positive

open Finset
variable {X Y : Type} {f : X → Y → Bool} {b : Bool} {n : ℕ}

open scoped Classical in
def bit (A : Set X) (x : X) : ℝ := if x ∈ A then 1 else 0

theorem bit_range (A : Set X) (x : X) : 0 ≤ bit A x ∧ bit A x ≤ 1 := by
  classical
  unfold bit
  split <;> norm_num

theorem score_of_cover (h : Covers f b n) :
    ∃ z : X → Y → ℝ, Cost z n ∧ (∀ x y, f x y = b → 1 ≤ z x y) ∧
      (∀ x y, f x y ≠ b → z x y = 0) := by
  classical
  obtain ⟨A,B,hc⟩ := h
  let g (i : Fin n) (x : X) (y : Y) := bit (A i) x * bit (B i) y
  have hp (i x y) : 0 ≤ g i x y :=
    mul_nonneg (bit_range _ _).1 (bit_range _ _).1
  have hu (i) : Cost (g i) 1 := by
    refine Cost.separable _ _ (fun _ => (bit_range _ _).1) (fun _ => (bit_range _ _).1)
      (fun x y => ?_) zero_le_one
    simpa only [one_mul] using mul_le_mul (bit_range (A i) x).2
      (bit_range (B i) y).2 (bit_range _ _).1 zero_le_one
  refine ⟨∑ i, g i,?_,?_,?_⟩
  · simpa only [Fintype.card_fin,card_univ,mul_one] using Cost.total g univ
      (fun i _ => hu i)
  · intro x y he
    obtain ⟨i,hi,hj⟩ := (hc x y).mp he
    simp only [Finset.sum_apply]
    apply le_trans _ (single_le_sum (f := fun j => g j x y)
      (fun j _ => hp j x y) (mem_univ i))
    simp [g,bit,hi,hj]
  intro x y he
  simp only [Finset.sum_apply]
  apply sum_eq_zero
  intro i _
  by_cases hx : x ∈ A i
  · have hy : y ∉ B i := fun hy => he ((hc x y).mpr ⟨i,hx,hy⟩)
    simp [g,bit,hy]
  simp [g,bit,hx]

theorem claim_iff_scores : Claim ↔ PolyScores := by
  refine ⟨fun hc => ?_,PolyScores.claim⟩
  obtain ⟨A,p,h⟩ := claim_iff_menus.mp hc
  refine ⟨A,p,fun X Y _ _ _ _ f _ => ?_⟩
  let k := A*height (bitMatrix f).rank ^ p
  have hz (b) := score_of_cover ((covers_iff_menu f b (Nat.two_pow_pos k)).mpr (h X Y f b))
  choose G hG hp hm using hz
  refine ⟨G,k,1,by rw [mul_one],fun b => ?_,?_⟩
  · exact_mod_cast hG b
  have hu : rowCost G f 1 false = 0 := by
    apply sum_eq_zero
    intro x _
    apply sum_eq_zero
    intro y _
    simp only [Bool.false_eq_true,ite_false,pow_one]
    exact hm _ _ _ (by cases f x y <;> decide)
  have hh : (Fintype.card X : ℝ)*Fintype.card Y ≤ rowCost G f 1 true := by
    have he : (Fintype.card X : ℝ)*Fintype.card Y =
        ∑ _x : X, ∑ _y : Y, (1:ℝ) := by simp
    rw [he]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => by
      simpa only [ite_true,pow_one] using hp (f x y) x y rfl
  refine ⟨hh,?_,hu.ge⟩
  rw [hu,mul_zero]
  exact (by positivity : (0:ℝ) ≤ (Fintype.card X:ℝ)*Fintype.card Y).trans hh

end LogRank.Positive
