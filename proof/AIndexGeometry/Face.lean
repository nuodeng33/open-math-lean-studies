module

public import AIndexGeometry.Homotopy

@[expose] public section
namespace MultiplicationBudget.AIndexGeometry
open unitInterval Set
open MultiplicationBudget.AIndexGrid MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

def shift (c q : ℝ × ℝ) : ℝ × ℝ := (c.1+q.1,c.2+q.2)

theorem linear_shift (a b c : ℝ) (s : I) : c+linear (a-c) (b-c) s = linear a b s := by unfold linear; ring

theorem linear_rev (a b : ℝ) (s : I) : linear a b (σ s) = linear b a s := by
  unfold linear
  rw [coe_symm_eq]
  ring

theorem face_eq_rect (P : PlaneData) (i j : ℕ) (c : ℝ × ℝ) (u : I) :
    P.edges.faceLoop i j u = P.direction (shift c
      (rect (P.X i-c.1) (P.X (i+1)-c.1) (P.Y j-c.2) (P.Y (j+1)-c.2) u)) := by
  unfold EdgeGrid.faceLoop rect
  apply sync_trans (fun z q => z = P.direction (shift c q))
  · apply sync_trans (fun z q => z = P.direction (shift c q))
    · apply sync_trans (fun z q => z = P.direction (shift c q))
      · intro s
        change P.direction (pointH P.X P.Y i j s) = P.direction
          (shift c (linear (P.X i-c.1) (P.X (i+1)-c.1) s,linear (P.Y j-c.2) (P.Y j-c.2) s))
        simp [pointH,shift,linear_shift]
        simp [linear]
      · intro s
        change P.direction (pointV P.X P.Y (i+1) j s) = P.direction
          (shift c (linear (P.X (i+1)-c.1) (P.X (i+1)-c.1) s,linear (P.Y j-c.2) (P.Y (j+1)-c.2) s))
        simp [pointV,shift,linear_shift]
        simp [linear]
    · intro s
      change P.direction (pointH P.X P.Y i (j+1) (σ s)) = P.direction
        (shift c (linear (P.X (i+1)-c.1) (P.X i-c.1) s,linear (P.Y (j+1)-c.2) (P.Y (j+1)-c.2) s))
      simp [pointH,shift,linear_shift,linear_rev]
      simp [linear]
  · intro s
    change P.direction (pointV P.X P.Y i j (σ s)) = P.direction
      (shift c (linear (P.X i-c.1) (P.X i-c.1) s,linear (P.Y (j+1)-c.2) (P.Y j-c.2) s))
    simp [pointV,shift,linear_shift,linear_rev]
    simp [linear]

theorem face_circle_winding (P : PlaneData) (i j : ℕ) (c : ℝ × ℝ) (R : ℝ)
    (hR : 0<R) (hL : P.X i-c.1≤-R) (hRr : R≤P.X (i+1)-c.1)
    (hB : P.Y j-c.2≤-R) (hT : R≤P.Y (j+1)-c.2)
    (hsmall : ∀ q ∈ punctured (P.X i-c.1) (P.X (i+1)-c.1) (P.Y j-c.2) (P.Y (j+1)-c.2),
      shift c q ∈ P.D ∧ P.field (shift c q) ≠ 0) :
    ∃ δ : Path (P.direction (shift c (circlePoint R a0))) (P.direction (shift c (circlePoint R a0))),
      (∀ u, δ u=P.direction (shift c (circlePoint R (a0+2*Real.pi*(u:ℝ))))) ∧
      loopWinding (P.edges.faceLoop i j) = loopWinding δ := by
  let F : ℝ × ℝ → AddCircle (2*Real.pi) := P.direction ∘ shift c
  have hF : ContinuousOn F (punctured (P.X i-c.1) (P.X (i+1)-c.1) (P.Y j-c.2) (P.Y (j+1)-c.2)) :=
    P.direction_cont.comp (by unfold shift; fun_prop) hsmall
  obtain ⟨γ,δ,hγ,hδ,hw⟩ := rect_circle_winding F _ _ _ _ R hR hL hRr hB hT hF
  refine ⟨δ,hδ,?_⟩
  have he : increment (P.edges.faceLoop i j) = increment γ := by
    apply increment_congr
    intro u
    rw [hγ,face_eq_rect]
    rfl
  rw [loop_increment,loop_increment] at he
  have he' : loopWinding (P.edges.faceLoop i j) = loopWinding γ := by exact_mod_cast he
  exact he'.trans hw
end
end MultiplicationBudget.AIndexGeometry
