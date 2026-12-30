import KSFullPlaneLattice

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul

abbrev Cell (p : ℕ) := {w : Fin (p+1) → Δ // w 0 = 0}

def base : Cell 0 := ⟨fun _ => 0,rfl⟩
def pair (a : Δ) : Cell 1 := ⟨![0,a],rfl⟩

theorem cellZero (w : Cell 0) : w = base := by
  apply Subtype.ext
  funext i
  fin_cases i
  exact w.property

def tag {p : ℕ} (w : Cell (p+1)) (i : ℕ) := w.val (KSKoszul.drop i 0)

def erase {p : ℕ} (w : Cell (p+1)) (i : ℕ) : Cell p :=
  ⟨fun k => w.val (KSKoszul.drop i k) - tag w i,sub_self _⟩

theorem secondTag {p : ℕ} (w : Cell (p+2)) (i j : ℕ) :
    tag (erase w i) j = w.val (KSKoszul.drop i (KSKoszul.drop j 0))-tag w i := rfl

theorem dropSame {p : ℕ} (w : Cell (p+2)) {i j : ℕ} (h : i ≤ j) :
    erase (erase w (j+1)) i = erase (erase w i) j := by
  apply Subtype.ext
  funext t
  simp only [erase,tag,sub_sub_sub_cancel_right,dropDrop h]

theorem shiftSame {p : ℕ} (w : Cell (p+2)) {i j : ℕ} (h : i ≤ j) :
    tag w (j+1) + tag (erase w (j+1)) i =
      tag w i + tag (erase w i) j := by
  rw [secondTag,secondTag,dropDrop h]
  abel

theorem firstTag (w : Cell 1) : tag w 0 = w.val 1 := rfl

theorem lastTag (w : Cell 1) : tag w 1 = 0 := w.property

end
end KSPlane