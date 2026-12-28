module

public import AIndexGeometry.Subdivision

@[expose] public section
namespace MultiplicationBudget.AIndexGeometry
open unitInterval Set
open MultiplicationBudget.AIndexGrid MultiplicationBudget.AEndWinding
noncomputable section
local instance : Fact (0 < (2*Real.pi : ℝ)) := ⟨by positivity⟩

theorem chain_interval (F : ℝ → AddCircle (2*Real.pi)) (X : ℕ → ℝ) (hX : Monotone X)
    (e : ∀ i, Path (F (X i)) (F (X (i+1)))) (he : ∀ i u, e i u=F (linear (X i) (X (i+1)) u))
    (n : ℕ) (hF : ContinuousOn F (Icc (X 0) (X n))) :
    increment (chain (F ∘ X) e n) = increment (intervalPath F (hX (Nat.zero_le n)) hF) := by
  induction n with
  | zero =>
    rw [chain,increment_refl]
    have h : increment (intervalPath F (hX (Nat.zero_le 0)) hF) = increment (Path.refl (F (X 0))) := by
      apply increment_congr; intro u
      change F (linear (X 0) (X 0) u) = F (X 0)
      simp [linear]
    rw [h,increment_refl]
  | succ n ih =>
    rw [chain,increment_trans,ih (hF.mono (Set.Icc_subset_Icc le_rfl (hX (Nat.le_succ n))))]
    rw [interval_increment_split F (hX (Nat.zero_le n)) (hX (Nat.le_succ n)) hF]
    congr 1
    apply increment_congr
    exact he n

theorem outer_eq_rect (P : PlaneData) (m n : ℕ) (c : ℝ × ℝ)
    (hX : Monotone P.X) (hY : Monotone P.Y)
    (hbot : ∀ x ∈ Icc (P.X 0) (P.X m), (x,P.Y 0) ∈ P.D ∧ P.field (x,P.Y 0) ≠ 0)
    (htop : ∀ x ∈ Icc (P.X 0) (P.X m), (x,P.Y n) ∈ P.D ∧ P.field (x,P.Y n) ≠ 0)
    (hleft : ∀ y ∈ Icc (P.Y 0) (P.Y n), (P.X 0,y) ∈ P.D ∧ P.field (P.X 0,y) ≠ 0)
    (hright : ∀ y ∈ Icc (P.Y 0) (P.Y n), (P.X m,y) ∈ P.D ∧ P.field (P.X m,y) ≠ 0) :
    ∃ γ : Path (P.direction (P.X 0,P.Y 0)) (P.direction (P.X 0,P.Y 0)),
      (∀ u, γ u=P.direction (shift c (rect (P.X 0-c.1) (P.X m-c.1) (P.Y 0-c.2) (P.Y n-c.2) u))) ∧
      loopWinding (P.edges.outerLoop m n) = loopWinding γ := by
  let f (j : ℕ) (x : ℝ) := P.direction (x,P.Y j)
  let g (i : ℕ) (y : ℝ) := P.direction (P.X i,y)
  have cf0 : ContinuousOn (f 0) (Icc (P.X 0) (P.X m)) := P.direction_cont.comp (by fun_prop) hbot
  have cfn : ContinuousOn (f n) (Icc (P.X 0) (P.X m)) := P.direction_cont.comp (by fun_prop) htop
  have cg0 : ContinuousOn (g 0) (Icc (P.Y 0) (P.Y n)) := P.direction_cont.comp (by fun_prop) hleft
  have cgm : ContinuousOn (g m) (Icc (P.Y 0) (P.Y n)) := P.direction_cont.comp (by fun_prop) hright
  let b := intervalPath (f 0) (hX (Nat.zero_le m)) cf0
  let t := intervalPath (f n) (hX (Nat.zero_le m)) cfn
  let l := intervalPath (g 0) (hY (Nat.zero_le n)) cg0
  let r := intervalPath (g m) (hY (Nat.zero_le n)) cgm
  let γ : Path (P.direction (P.X 0,P.Y 0)) (P.direction (P.X 0,P.Y 0)) :=
    (((b.trans r).trans t.symm).trans l.symm)
  have hb' : increment (P.edges.horizontalRow 0 m) = increment b :=
    chain_interval (f 0) P.X hX (fun i => P.edges.horizontal i 0) (fun _ _ => rfl) m cf0
  have ht' : increment (P.edges.horizontalRow n m) = increment t :=
    chain_interval (f n) P.X hX (fun i => P.edges.horizontal i n) (fun _ _ => rfl) m cfn
  have hl' : increment (P.edges.verticalColumn 0 n) = increment l :=
    chain_interval (g 0) P.Y hY (P.edges.vertical 0) (fun _ _ => rfl) n cg0
  have hr' : increment (P.edges.verticalColumn m n) = increment r :=
    chain_interval (g m) P.Y hY (P.edges.vertical m) (fun _ _ => rfl) n cgm
  refine ⟨γ,?_,?_⟩
  · intro u
    unfold γ rect
    apply sync_trans (fun z q => z=P.direction (shift c q))
    · apply sync_trans (fun z q => z=P.direction (shift c q))
      · apply sync_trans (fun z q => z=P.direction (shift c q))
        · intro s
          change P.direction (linear (P.X 0) (P.X m) s,P.Y 0) = _
          change _ = P.direction (shift c (linear (P.X 0-c.1) (P.X m-c.1) s,linear (P.Y 0-c.2) (P.Y 0-c.2) s))
          simp [shift,linear]
          congr 2; ring
        · intro s
          change P.direction (P.X m,linear (P.Y 0) (P.Y n) s) = _
          change _ = P.direction (shift c (linear (P.X m-c.1) (P.X m-c.1) s,linear (P.Y 0-c.2) (P.Y n-c.2) s))
          simp [shift,linear]
          congr 2; ring
      · intro s
        change P.direction (linear (P.X 0) (P.X m) (σ s),P.Y n) = _
        change _ = P.direction (shift c (linear (P.X m-c.1) (P.X 0-c.1) s,linear (P.Y n-c.2) (P.Y n-c.2) s))
        simp [shift,linear]
        congr 2; ring
    · intro s
      change P.direction (P.X 0,linear (P.Y 0) (P.Y n) (σ s)) = _
      change _ = P.direction (shift c (linear (P.X 0-c.1) (P.X 0-c.1) s,linear (P.Y n-c.2) (P.Y 0-c.2) s))
      simp [shift,linear]
      congr 2; ring
  · have hw : increment (P.edges.outerLoop m n) = increment γ := by
      simp only [EdgeGrid.outerLoop,γ,increment_trans,increment_symm,hb',ht',hl',hr']
    rw [loop_increment,loop_increment] at hw
    exact_mod_cast hw
end
end MultiplicationBudget.AIndexGeometry
