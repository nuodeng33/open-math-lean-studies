import KumSphere
namespace KumData.Orbit
open Finset
noncomputable section

def lane (side : Bool) (l : Lab) (j : Pt) :=
  if side then mark l 2 j + mark l 3 j else mark l 0 j + mark l 1 j

theorem commonLabel (l : Lab) (j : Pt) (side : Bool) :
    lane side l j = sRow l j := by
  cases side
  · exact (common l j).1
  · exact (common l j).2

def Marked (s : Bool) (a b c d : ℝ) : Prop :=
  ∃ (μ v : Lab → ℝ) (p : Lab → Pt → ℝ),
    ((∑ l, μ l) = 1 ∧ (∑ l, μ l * (v l * (3/5))) = a ∧
    (∀ i j, (∑ l, μ l * (p l i * ((lane s l j:ℝ)/5))) = control i j b c d)) ∧
   (∀ l, 0 ≤ μ l) ∧ (∀ l, v l ^ 2 + (∑ i, p l i ^ 2) ≤ 1)

theorem readEquiv (s : Bool) (a b c d : ℝ) :
    Marked s a b c d ↔ Realized a b c d := by
  simp only [Marked,commonLabel,Realized,UnitSpin,z]

theorem fromMarks (s : Bool) (a b c d : ℝ) :
    Marked s a b c d ↔ radius a b c d ≤ 1 :=
  (readEquiv s a b c d).trans sharp

theorem sharpFromMarks (s : Bool) (x : ℝ) :
    Marked s x x x x ↔ 9275*x^2 ≤ 18 :=
  (readEquiv s x x x x).trans (commonScale x)

end
end KumData.Orbit
