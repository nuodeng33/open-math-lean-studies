module

public import LogRank.HilbertObstruction

/-! Select one rectangle by comparing areas after a power penalty
on its actual error density with a positive lower cutoff. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Correlation

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}
    {b : Bool} {a K p : ℕ} {ε : ℝ} {S : Finset X} {T : Finset Y}

def Best (f : X → Y → Bool) (b : Bool) (ε : ℝ) (a : ℕ)
    (S : Finset X) (T : Finset Y) : Prop :=
  ∀ (A : Finset X) (D : Finset Y),
    (A.card:ℝ)*D.card*(max ε (rate f b S T))^a ≤
      (S.card:ℝ)*T.card*(max ε (rate f b A D))^a

theorem select (f : X → Y → Bool) (b : Bool) (hε : 0 < ε) (a : ℕ) :
    ∃ S T, Best f b ε a S T := by
  classical
  let F (w : Finset X × Finset Y) :=
    (w.1.card:ℝ)*w.2.card/(max ε (rate f b w.1 w.2))^a
  obtain ⟨⟨S,T⟩,_,hh⟩ := univ.exists_max_image F univ_nonempty
  refine ⟨S,T,fun A D => ?_⟩
  exact (div_le_div_iff₀ (pow_pos (lt_max_of_lt_left hε) a)
    (pow_pos (lt_max_of_lt_left hε) a)).mp (hh (A,D) (mem_univ _))

omit [Fintype X] [Fintype Y] in
theorem inside_rate (A : Finset ↥S) (D : Finset ↥T) :
    rate f b (ambient A) (ambient D) = rate (block f S T) b A D := by
  rw [rate,SignTest.miss_ambient,stable_ambient_card,stable_ambient_card]
  rfl

omit [Fintype X] [Fintype Y] in
theorem full_rate :
    rate (block f S T) b univ univ = rate f b S T := by
  rw [rate,SparsePhase.count_inside,card_univ,card_univ,Fintype.card_coe,Fintype.card_coe]
  rfl

omit [Fintype X] [Fintype Y] in
theorem Best.calibrated
    (h : Best f b ε (exponent K p) S T) (hε : 0 < ε)
    (he : 2*ε ≤ rate f b S T) (hs : 2*rate f b S T ≤ 1) :
    Calibrated (block f S T) b K p (rate f b S T) := by
  let e := rate f b S T
  have hp : 0 < rate f b S T := by linarith
  refine ⟨hp,hs,full_rate,fun A D _ _ => ?_⟩
  have ht := h (ambient A) (ambient D)
  rw [inside_rate,stable_ambient_card,stable_ambient_card,
    max_eq_right (show ε ≤ rate f b S T by linarith)] at ht
  rw [Fintype.card_coe,Fintype.card_coe]
  let r := rate (block f S T) b A D
  have hm : max ε r ≤ max (1/2) (r/e)*e := by
    rw [max_mul_of_nonneg _ _ hp.le,div_mul_cancel₀ _ hp.ne']
    exact max_le_max (by linarith) le_rfl
  apply le_of_mul_le_mul_right _ (pow_pos hp (exponent K p))
  apply ht.trans
  rw [mul_assoc ((S.card:ℝ)*T.card),← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_left hε.le) hm _)
    (by positivity)

end LogRank.Correlation
