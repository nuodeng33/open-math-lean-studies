module

public import LogRank.LeverageMask

/-! On a hard table, extending a function space by restrictions
along each of many columns forces most row leverages to increase. -/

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

def restrictTo (f : X → Y → Bool) (y : Y) (b : Bool) (v : X → ℝ) :=
  fun i => if f i y = b then v i else 0

def Splits (f : X → Y → Bool) (T : Finset Y) (V W : Functions X) :=
  ∀ y ∈ T, ∀ b, ∀ v ∈ V, restrictTo f y b v ∈ W

omit [Fintype Y] in
theorem restrict_norm (f : X → Y → Bool) (y : Y) (b : Bool) (v : X → ℝ) :
    (restrictTo f y b v) ⬝ᵥ (restrictTo f y b v) ≤ v ⬝ᵥ v := by
  apply sum_le_sum
  intro i _
  unfold restrictTo
  split
  · exact le_rfl
  simpa only [zero_mul] using (mul_self_nonneg (v i))

variable {T : Finset Y} {V W : Functions X}

omit [Fintype Y] in
theorem Splits.mark (hs : Splits f T V W) {x : X} {y : Y}
    (F : Frame V) (G : Frame W) (hx : 0 < F.lev x)
    (he : G.lev x ≤ (u:ℝ)^2 * F.lev x) (hy : y ∈ T) :
    Shows f G u x y := by
  let v := F.op.col x
  have h0 : v x = F.lev x := rfl
  let w := restrictTo f y (f x y) v
  have hm : w x = F.lev x := by simp [w,restrictTo,h0]
  refine ⟨w,hs y hy _ _ (F.member x),hm.trans_ne hx.ne',?_,?_⟩
  · intro i hi; simp [w,restrictTo,hi]
  have hw : w ⬝ᵥ w ≤ F.lev x := (restrict_norm _ _ _ _).trans_eq (F.len x)
  rw [hm,sq (F.lev x),← mul_assoc]
  exact mul_le_mul he hw (nn _) (by have := G.nonneg x; positivity)

theorem population_rectangle {P : X → Y → Prop} {S : Finset X}
    (h : ∀ x ∈ S, ∀ y ∈ T, P x y) : S.card*T.card ≤ population P := by
  classical
  rw [Nat.mul_comm,← smul_eq_mul,← sum_const,population]
  apply le_trans _ (sum_le_sum_of_subset (subset_univ T))
  apply sum_le_sum
  intro y hy
  exact card_le_card (fun x hx => mem_filter.mpr ⟨mem_univ _,h x hx y hy⟩)

open scoped Classical in
def slowRows (u : ℕ) (F : Frame V) (G : Frame W) :=
  univ.filter fun x => 0 < F.lev x ∧ G.lev x ≤ (u:ℝ)^2 * F.lev x

theorem slow_few (hu : 0 < u) (hf : ¬Rich u f)
    (hs : Splits f T V W) (F : Frame V) (G : Frame W)
    (hd : finrank ℝ W ≤ 2^u) :
    2^u * ((slowRows u F G).card * T.card) < Fintype.card X * Fintype.card Y := by
  classical
  apply lt_of_le_of_lt _ (sparse_shows hu hf G hd)
  apply Nat.mul_le_mul_left
  apply population_rectangle
  intro x hx
  have hh := (mem_filter.mp hx).2
  exact fun _ hy => hs.mark F G hh.1 hh.2 hy

end LogRank.Angle
