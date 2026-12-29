module

public import LogRank.LocalMaskCriterion

/-! A trace bound for the actual weighted kernel. The spectrum of the omitted part matters only through its total mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

/-- A lower approximation to the Gram matrix under the uniform measure.
It may be selected separately on each list being tested. -/
def Small (t : ℝ) (z : X → Z → ℝ) (k : ℕ) : Prop :=
  ∃ P : Matrix X X ℝ, (squareAt (fair X) (kernel t z) - P).PosSemidef ∧
    P.rank ≤ k ∧ 7/8 ≤ P.trace

variable {L : Matrix X X ℝ} {S : X → Finset X}

theorem event_bound [Nonempty X] (h : Bridge (fair X) t z L) (ha : Small t z k)
    (hb : 0 ≤ b) (hs : ∀ i, ∑ j ∈ S i, fair X j ≤ b) :
    event L S ≤ 2*b*k+1/4 := by
  obtain ⟨M,hM,hr',htr⟩ := ha
  obtain ⟨U,h₁,h₂⟩ := projection M
  have hid : M*U*(M*U)=M*U := by rw [← Matrix.mul_assoc,h₂]
  have hr : ((M*U).rank:ℝ) ≤ k := by
    exact_mod_cast (rank_mul_le_left M U).trans hr'
  have hp := fair_law X
  have hm := event_low S (fair X) h₁ hid (A := L) (fun i => (h.cols hp.1 i).le) hs
  have hh : (L*Lᵀ-M).PosSemidef := by
    rw [sym h.1,h.2]; exact hM
  have hd' := mass_project h₁ hid hh h₂
  rw [h.mass hp] at hd'
  have hl : 2*Angle.mass (L-M*U*L) ≤ 1/4 := by linarith only [htr,hd']
  rw [mul_assoc]
  exact (event_split L (M*U*L) S).trans (add_le_add (mul_le_mul_of_nonneg_left
    (hm.trans (mul_le_mul_of_nonneg_left hr hb)) (by norm_num)) hl)

theorem large [Nonempty X] (h : Bridge (fair X) t z L) (ha : Small t z k)
    (hh : 1/2 ≤ event L S) :
    ∃ i, Fintype.card X ≤ 8*k*(S i).card := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ (fun i => (S i).card) univ_nonempty
  let b := ((S i).card:ℝ) * (Fintype.card X:ℝ)⁻¹
  have hb : ∀ j, ∑ l ∈ S j, fair X l ≤ b := by
    intro j
    simp only [fair,sum_const,nsmul_eq_mul,b]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi j (mem_univ j)) (by positivity)
  have hu := event_bound h ha (by unfold b; positivity) hb
  have hx : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨i,?_⟩
  have h₀ : 1 ≤ (Fintype.card X:ℝ)⁻¹ * (8*k*(S i).card) := by
    unfold b at hu
    linarith only [hh,hu]
  rw [le_inv_mul_iff₀ hx,mul_one] at h₀
  exact_mod_cast h₀

end LogRank.TraceCover
