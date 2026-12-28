module
public import KhanSieve.RepeatBound

@[expose] public section
open MultiplicationBudget.KhanBounds MultiplicationBudget.KhanSieve
namespace MF25.PrefixFreedom
def top (D : Finset ℕ) : ℕ := D.sup id
def paid (h n e : ℕ) := if n=4 then max e (12-h) else e
lemma paid_ge (h n e : ℕ) : e≤paid h n e := by unfold paid;split <;> omega
inductive CutTrack (h : ℕ) : Finset ℕ→ℕ→ℕ→Prop where
  | start : CutTrack h {0,1} 0 0
  | step {D : Finset ℕ} {n e a b z : ℕ} (old : CutTrack h D n e) (ok : Choice D a b z) (cap : RepeatBound D a b z) :
      CutTrack h (insert z D) (n+1) (paid h n e+fee D n a b z)
lemma top_step_le {D : Finset ℕ} {a b z : ℕ} (h : Choice D a b z) : top (insert z D)≤2*top D := by
  have ha : a≤top D:=Finset.le_sup (f:=id) h.left
  have hb : b≤top D:=Finset.le_sup (f:=id) h.right
  have hz := h.le
  unfold top
  rw [Finset.sup_insert]
  change max z (top D)≤2*top D
  omega
end MF25.PrefixFreedom
