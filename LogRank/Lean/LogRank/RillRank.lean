module

public import LogRank.RillEndLog
public import LogRank.RillEndSharp
public import LogRank.RillRunBefore
public import LogRank.RillTransfer
public import LogRank.RowCodesReduced
public import LogRank.Messages

/-! The ordinary real rank bound with every coefficient strictly above the square root of eight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RillRun

open Real Matrix LogRankConjecture Filter
variable {c : ℝ}

private theorem schedule_ready (n : ℕ) (hn : 8 ≤ n) : Before n :=
  before hn (Square.Fast.Brook.Rill.window_inverse hn)

theorem rank_bound {n : ℕ} (hn : 8 ≤ n) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (√8 * (((n:ℝ)+4)/((n:ℝ)-1))^2 * √(J * log J)) := by
  simpa only [coefficient hn] using (schedule_ready n hn).leading hn

theorem unrestricted (hc : √8 < c) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (c * √(J * log J)) :=
  leading schedule_ready hc

theorem standard_bound (hc : √8 < c) :
    ∀ᶠ r : ℕ in atTop, ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      (detCommComplexity f:ℝ)+1 ≤ exp (c * √(log (r:ℝ) * log (log (r:ℝ)))) :=
  standard schedule_ready hc

universe u v

private theorem relabel_bound {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
    {r : ℕ} {b : ℝ}
    (h : ∀ (A B : Type) [Fintype A] [Fintype B] (g : A → B → Bool),
      (commMatrix g).rank ≤ r → (detCommComplexity g:ℝ)+1 ≤ b)
    (f : X → Y → Bool) (hf : (commMatrix f).rank ≤ r) :
    (detCommComplexity f:ℝ)+1 ≤ b := by
  let e := Fintype.equivFin X
  let g := Fintype.equivFin Y
  let F := fun i j => f (e.symm i) (g.symm j)
  have hr : (commMatrix F).rank = (commMatrix f).rank :=
    (commMatrix f).rank_submatrix e.symm g.symm
  obtain ⟨P,he,hd⟩ := computes_min F
  obtain ⟨Q,hq,hQ⟩ := pull_protocol P e g
  have hmin : detCommComplexity f ≤ detCommComplexity F := by
    apply Nat.sInf_le
    refine ⟨Q,?_,hq.trans_le hd⟩
    funext x y
    simp only [hQ,he,F,Equiv.symm_apply_apply]
  exact (add_le_add_left (Nat.cast_le.mpr hmin) 1).trans (h _ _ F (hr.trans_le hf))

theorem unrestricted_all (hc : √8 < c) :
    ∀ᶠ r : ℕ in atTop, ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      let J := 2+log ((r:ℝ)+1)
      (detCommComplexity f:ℝ)+1 ≤ exp (c * √(J * log J)) := by
  filter_upwards [unrestricted hc] with r hr X Y _ _ f hf
  exact relabel_bound hr f hf

theorem standard_bound_all (hc : √8 < c) :
    ∀ᶠ r : ℕ in atTop, ∀ (X : Type u) (Y : Type v) [Fintype X] [Fintype Y] (f : X → Y → Bool),
      (commMatrix f).rank ≤ r →
      (detCommComplexity f:ℝ)+1 ≤ exp (c * √(log (r:ℝ) * log (log (r:ℝ)))) := by
  filter_upwards [standard_bound hc] with r hr X Y _ _ f hf
  exact relabel_bound hr f hf

end LogRank.RillRun
