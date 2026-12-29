import OddCommon

noncomputable section
namespace OddCube
variable {V W : Type}

variable {n : ℕ}

structure EvenRow (Y : Row n) : Prop where
  cont : ∀ i, ContinuousOn (Y i) (board n)
  even : ∀ i x, x ∈ board n → Y i (-x) = Y i x

def highest (Y : Row n) := Finset.univ.sup' Finset.univ_nonempty Y

theorem highest_eval (Y : Row n) (x : Domain n) :
    highest Y x = Finset.univ.sup' Finset.univ_nonempty (fun i => Y i x) := by
  exact Finset.sup'_apply _ _ _

theorem highest_has (Y : Row n) (x : Domain n) :
    ∃ i, highest Y x = Y i x := by
  rw [highest_eval]
  obtain ⟨i,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => Y i x)
  exact ⟨i,h⟩

theorem highest_ge (Y : Row n) (x : Domain n) (i) : Y i x ≤ highest Y x := by
  rw [highest_eval]
  exact Finset.le_sup' (fun i => Y i x) (Finset.mem_univ i)

def score (M D r c : ℝ) := (M-D+max 0 (-(c*r))) * c

def adjusted (D C : Row n) : Row n :=
  fun i x => score (highest D x) (D i x) (C 0 x) (C i x)

theorem oddAdjusted {D C : Row n} (hd : EvenRow D) (hc : OddRow C) :
    OddRow (adjusted D C) := by
  constructor
  · intro i
    have h : ContinuousOn (highest D) (board n) :=
      ContinuousOn.finset_sup' _ fun j _ => hd.cont j
    exact ((h.sub (hd.cont i)).add
      (continuousOn_const.sup ((hc.cont i).mul (hc.cont 0)).neg)).mul (hc.cont i)
  · intro i x hx
    have e : highest D (-x) = highest D x := by
      rw [highest_eval,highest_eval]
      simp_rw [hd.even _ x hx]
    unfold adjusted score
    rw [e,hd.even _ x hx,hc.odd _ x hx,hc.odd _ x hx,neg_mul_neg,mul_neg]

end OddCube
