module

public import AIndexGeometry.ZeroGrid

@[expose] public section
namespace MultiplicationBudget.AIndexGeometry
open unitInterval Set Finset
open scoped BigOperators
open MultiplicationBudget.AIndexGrid MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def hasLocalIndex (F : ℝ × ℝ → ℂ) (q : ℝ × ℝ) (k : ℤ) : Prop :=
  ∃ ε>0, ∀ R, 0<R → R<ε → ∃ δ : Path (phase (F (shift q (circlePoint R a0))))
    (phase (F (shift q (circlePoint R a0)))),
    (∀ u, δ u=phase (F (shift q (circlePoint R (a0+2*Real.pi*(u:ℝ)))))) ∧ loopWinding δ=k

namespace ZeroGrid
variable {Z : Finset (ℝ × ℝ)} {a b c d : ℝ} (G : ZeroGrid Z a b c d)

theorem local_face_index (F : ℝ × ℝ → ℂ) (hF : ContinuousOn F (box a b c d))
    (hz : ∀ q ∈ box a b c d, F q=0 ↔ q∈Z) (q : ℝ × ℝ) (hq : q∈Z) (k : ℤ)
    (hlocal : hasLocalIndex F q k) :
    loopWinding ((G.planeData F hF hz).edges.faceLoop (G.cell q).1 (G.cell q).2) = k := by
  let i := (G.cell q).1
  let j := (G.cell q).2
  have hi : i<G.m := (G.cell_range q hq).1
  have hj : j<G.n := (G.cell_range q hq).2
  have hinside := G.cell_inside q hq
  change G.X i<q.1 ∧ q.1<G.X (i+1) ∧ G.Y j<q.2 ∧ q.2<G.Y (j+1) at hinside
  obtain ⟨ε,hε,hloc⟩ := hlocal
  let R := min ε (min (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2))))/2
  have hmin : 0<min ε (min (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2)))) := by
    apply lt_min hε
    apply lt_min (sub_pos.mpr hinside.1)
    apply lt_min (sub_pos.mpr hinside.2.1)
    exact lt_min (sub_pos.mpr hinside.2.2.1) (sub_pos.mpr hinside.2.2.2)
  have hR : 0<R := by unfold R; linarith
  have hRε : R<ε := by unfold R; linarith [min_le_left ε (min (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2))))]
  have hleft : G.X i-q.1≤-R := by
    dsimp [R]
    have h := min_le_right ε (min (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2))))
    have h' := min_le_left (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2)))
    linarith
  have hright : R≤G.X (i+1)-q.1 := by
    dsimp [R]
    have h := min_le_right ε (min (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2))))
    have h' := min_le_right (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2)))
    have h'' := min_le_left (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2))
    linarith
  have hbottom : G.Y j-q.2≤-R := by
    dsimp [R]
    have h := min_le_right ε (min (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2))))
    have h' := min_le_right (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2)))
    have h'' := min_le_right (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2))
    have h''' := min_le_left (q.2-G.Y j) (G.Y (j+1)-q.2)
    linarith
  have htop : R≤G.Y (j+1)-q.2 := by
    dsimp [R]
    have h := min_le_right ε (min (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2))))
    have h' := min_le_right (q.1-G.X i) (min (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2)))
    have h'' := min_le_right (G.X (i+1)-q.1) (min (q.2-G.Y j) (G.Y (j+1)-q.2))
    have h''' := min_le_right (q.2-G.Y j) (G.Y (j+1)-q.2)
    linarith
  let P := G.planeData F hF hz
  have hsmall (w : ℝ × ℝ) (hw : w ∈ punctured (P.X i-q.1) (P.X (i+1)-q.1) (P.Y j-q.2) (P.Y (j+1)-q.2)) :
      shift q w∈P.D ∧ P.field (shift q w)≠0 := by
    change w ∈ punctured (G.X i-q.1) (G.X (i+1)-q.1) (G.Y j-q.2) (G.Y (j+1)-q.2) at hw
    have h1 : G.X i≤(shift q w).1 := by change G.X i≤q.1+w.1; linarith [hw.1.1]
    have h2 : (shift q w).1≤G.X (i+1) := by change q.1+w.1≤G.X (i+1); linarith [hw.1.2.1]
    have h3 : G.Y j≤(shift q w).2 := by change G.Y j≤q.2+w.2; linarith [hw.1.2.2.1]
    have h4 : (shift q w).2≤G.Y (j+1) := by change q.2+w.2≤G.Y (j+1); linarith [hw.1.2.2.2]
    have hbox : shift q w∈box a b c d := ⟨(G.xbound i).1.trans h1,h2.trans (G.xbound (i+1)).2,
      (G.ybound j).1.trans h3,h4.trans (G.ybound (j+1)).2⟩
    refine ⟨hbox,?_⟩
    intro he
    have hwZ : shift q w∈Z := (hz _ hbox).mp he
    have hcell : G.cell (shift q w)=G.cell q := G.cell_unique i hi j hj _ hwZ h1 h2 h3 h4
    have hq' := G.cell_inj hwZ hq hcell
    have hfst := congrArg Prod.fst hq'
    have hsnd := congrArg Prod.snd hq'
    change q.1+w.1=q.1 at hfst
    change q.2+w.2=q.2 at hsnd
    exact hw.2 (Prod.ext (by linarith) (by linarith))
  obtain ⟨δ,hδ,hw⟩ := face_circle_winding P i j q R hR hleft hright hbottom htop hsmall
  obtain ⟨δ',hδ',hw'⟩ := hloc R hR hRε
  have he : increment δ = increment δ' := by
    apply increment_congr
    intro u
    rw [hδ,hδ']
    rfl
  rw [loop_increment,loop_increment] at he
  have he' : loopWinding δ=loopWinding δ' := by exact_mod_cast he
  exact hw.trans (he'.trans hw')

theorem degree_sum (F : ℝ × ℝ → ℂ) (hF : ContinuousOn F (box a b c d))
    (hz : ∀ q ∈ box a b c d, F q=0 ↔ q∈Z) (K : ℝ × ℝ → ℤ)
    (hlocal : ∀ q∈Z, hasLocalIndex F q (K q)) :
    loopWinding ((G.planeData F hF hz).edges.outerLoop G.m G.n) = ∑ q∈Z, K q := by
  rw [G.sum_local_faces F hF hz]
  apply Finset.sum_congr rfl
  intro q hq
  exact G.local_face_index F hF hz q hq (K q) (hlocal q hq)
end ZeroGrid
end
end MultiplicationBudget.AIndexGeometry
