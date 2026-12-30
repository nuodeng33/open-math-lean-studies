module

public import LogRank.MailStable

/-! Transfer cardinality bounds on Euclidean columns of stable row blocks
to exact bit messages, with natural logs in the selection hypothesis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Mail
open Finset LogRankConjecture

variable {X Y : Type} {a b r : ℕ} {τ : ℝ}

theorem col_card [Fintype X] [Fintype Y] (f : X → Y → Bool) :
    Nat.card (Set.range (fun y : Y => fun i => f i y)) =
      Nat.card (Set.range (col f)) := by
  let bit (y : Y) (i : X) := f i y
  let e : Set.range bit ≃ Set.range (col f) :=
    { toFun := fun u => Set.rangeFactorization (col f) (representative bit u)
      invFun := fun u => Set.rangeFactorization bit (representative (col f) u)
      left_inv := fun u => Subtype.ext
        (((col_injective f _ _).mp (representative_apply (col f)
          (Set.rangeFactorization (col f) (representative bit u)))).trans
            (representative_apply bit u))
      right_inv := fun u => Subtype.ext
        (((col_injective f _ _).mpr (representative_apply bit
          (Set.rangeFactorization bit (representative (col f) u)))).trans
            (representative_apply (col f) u)) }
  exact Nat.card_congr e

theorem mass_of_log {s t : ℕ} (hs : 0 < s) (ht : 0 < t)
    (h : Real.log (s : ℝ) - Real.log (t : ℝ) ≤ (a : ℝ)*Real.log 2) :
    s ≤ 2^a*t := by
  have hh : (s : ℝ) ≤ (2:ℝ)^a*t := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),Real.log_pow]
    exact sub_le_iff_le_add.mp h
  exact_mod_cast hh

/-- It suffices to count distinct Euclidean columns on nonempty row
restrictions satisfying the vanishing test. -/
theorem of_sturdy [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (hr : (commMatrix f).rank ≤ r) (ht : 0 < τ) (ha : τ*r ≤ (a : ℝ)*Real.log 2)
    (h : ∀ T : Finset X, T.Nonempty →
      let g := fun (i : ↥T) y => f i y
      let V := Submodule.span ℝ (Set.range (col g))
      Module.finrank ℝ V ≤ r → Sturdy V τ → Nat.card (Set.range (col g)) ≤ 2^b) :
    Reply f (a + height r) b := by
  apply of_local_sharp hr
  intro S hs
  obtain ⟨T,hT,hn,hl,hd,hv⟩ := select hr ht hs
  refine ⟨T,hT,hn,mass_of_log (card_pos.mpr hs) (card_pos.mpr hn) (hl.trans ha),?_⟩
  exact (col_card (fun (i : ↥T) y => f i y)).trans_le (h T hn hd hv)

end LogRank.Mail
