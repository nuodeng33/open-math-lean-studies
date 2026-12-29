module

public import LogRank.StatePickCloud

/-! One restricted set stabilizes the covariance of all its sufficiently large subsets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {z : Matrix X Z ℝ} {S T : Finset X}

def merit (z : Matrix X Z ℝ) (t : ℝ) (S : Finset X) :=
  t*(view z S).val + log S.card

def Chosen (z : Matrix X Z ℝ) (t : ℝ) (S : Finset X) : Prop :=
  ∀ T ⊆ S, T.Nonempty → merit z t T ≤ merit z t S

omit [Fintype Z] [Fintype X] in
theorem card_pos (h : S.Nonempty) : (0:ℝ) < S.card := by exact_mod_cast h.card_pos

omit [Fintype X] in
theorem pick (hz : ∀ x, z x ⬝ᵥ z x ≤ 1) (ht : 0 ≤ t) (hS : S.Nonempty) :
    ∃ T ⊆ S, T.Nonempty ∧ Chosen z t T ∧
      log ((S.card:ℝ)/T.card) ≤ t*(-(view z S).val) := by
  let U := S.powerset.filter fun V => V.Nonempty
  have hp : S ∈ U := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hS⟩
  obtain ⟨T,h₀,h⟩ := exists_max_image U (merit z t) ⟨S,hp⟩
  obtain ⟨ha,hT⟩ := mem_filter.mp h₀
  have hs := mem_powerset.mp ha
  refine ⟨T,hs,hT,fun W hw hn => h W (mem_filter.mpr
    ⟨mem_powerset.mpr (hw.trans hs),hn⟩),?_⟩
  rw [log_div (card_pos hS).ne' (card_pos hT).ne']
  have hh := h S hp
  unfold merit at hh
  linarith only [hh,mul_nonpos_of_nonneg_of_nonpos ht
    ((view z T).nonpos (avg_bounded hz _))]

omit [Fintype X] in
theorem Chosen.credit (h : Chosen z t T) (hs : S ⊆ T) :
    S.card*(t*(view z S).val) ≤ S.card*(t*(view z T).val)+T.card-S.card := by
  by_cases hn : S.Nonempty
  · have ha := card_pos hn
    have hb := card_pos (hn.mono hs)
    have hl := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div hb.ne' ha.ne'] at hl
    have ht := h S hs hn
    unfold merit at ht
    have he := mul_le_mul_of_nonneg_left
      (show t*(view z S).val-t*(view z T).val ≤ T.card/(S.card:ℝ)-1 by
        linarith only [ht,hl]) ha.le
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ ha.ne'] at he
    linarith only [he]
  simp only [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero,zero_mul,zero_add,sub_zero]
  positivity

end LogRank.StatePick
