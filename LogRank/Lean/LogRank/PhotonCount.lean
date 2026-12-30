module

public import LogRank.PhotonTree
public import LogRank.RowCodes

/-! The cost of distinguishing every row is controlled by the number of Hilbert space dimensions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Photon

open Finset Real
open scoped Classical
open Matrix LogRankConjecture StatePick
variable {X Y I J : Type} {r k d n m : ℕ} {f : X → Y → Bool}
variable {a b p q t : ℝ} {S T U : Finset X} {z : Matrix X I ℝ}
variable {A B D P Q : Matrix I I ℝ}

variable [Fintype I]

theorem entropy_cap (V : View A) (ha : A.trace = 1) :
    -V.val ≤ log (Fintype.card I) := by
  have he := V.sum_d.trans ha
  have hn : (0:ℝ) < Fintype.card I := by
    cases isEmpty_or_nonempty I with
    | inl hi => simp at he
    | inr hi => positivity
  have h := sum_le_sum (s := univ) fun i _ =>
    scale_log (V.nn i) (inv_pos.mpr hn)
  rw [sum_sub_distrib,sum_sub_distrib,← Finset.sum_mul,he,sum_const,card_univ,
    nsmul_eq_mul,mul_inv_cancel₀ hn.ne',log_inv] at h
  unfold View.val
  linarith

theorem count_tests (h : Tests f z q) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hX : Function.Injective f) [Fintype X] [Nonempty X] :
    q * log (Fintype.card X) ≤ log (Fintype.card I) := by
  have hs : (univ : Finset X).Nonempty := univ_nonempty
  simpa only [card_univ] using (h.tree hq hq' univ hs hX.injOn).trans
    (entropy_cap _ (trace_one h.unit hs))

theorem rows_bound [Fintype X] [Fintype Y] (h : Tests f z q)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    q * log (Fintype.card (Set.range f)) ≤ log (Fintype.card I) := by
  cases isEmpty_or_nonempty X with
  | inl he =>
    have ht : (Fintype.card (Set.range f)) = 0 := Fintype.card_eq_zero_iff.mpr
      ⟨by rintro ⟨_,⟨x,_⟩⟩; exact isEmptyElim x⟩
    rw [ht,Nat.cast_zero,log_zero,mul_zero]
    cases isEmpty_or_nonempty I with
    | inl hi => simp
    | inr hi => exact log_nonneg (by exact_mod_cast Fintype.card_pos (α := I))
  | inr he =>
    choose g hg using fun w : Set.range f => w.property
    let M : Matrix (Set.range f) I ℝ := Matrix.of (fun i => z (g i))
    have hM : Tests (fun i : Set.range f => f (g i)) M q := by
      refine ⟨fun i => h.unit _,?_⟩
      intro y c
      obtain ⟨P,hp,hi,h₁,h₂⟩ := h.pass y c
      exact ⟨P,hp,hi,fun x => h₁ (g x),fun x => h₂ (g x)⟩
    exact count_tests hM hq hq' (fun i j h₁ =>
      Subtype.ext ((hg i).symm.trans (h₁.trans (hg j))))

theorem protocol [Fintype X] [Fintype Y] (h : Tests f z q)
    (hq : 0 < q) (hq' : q ≤ 1) (hn : log (Fintype.card I) ≤ q * (n * log 2)) :
    Computes f (n+1) := by
  apply computes_row_count
  have hh := le_of_mul_le_mul_left ((rows_bound h hq.le hq').trans hn) hq
  by_contra! hu
  have hp : (0:ℝ) < 2^n := by positivity
  have hv := log_lt_log hp (by exact_mod_cast hu :
    (2:ℝ)^n < Fintype.card (Set.range f))
  rw [log_pow] at hv
  exact hv.not_ge hh

end LogRank.Photon
