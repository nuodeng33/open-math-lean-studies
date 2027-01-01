import DefectStepLift

noncomputable section
namespace DefectStep.Model

variable {M : Model} {j : ℕ}

/-- In the resolved two-graph geometry, edge is multiplication on
the centre by the weighted hyperplane class. -/
structure LiftAll (M : Model) (j : ℕ) : Prop where
  edgePush : ∀ c, M.push (M.edge c) = M.weight • M.X.L (M.push c)
  highSpread : ∀ s ∈ M.R.A (j : ℤ), ∃ a ∈ M.X.A ((j : ℤ) - 2),
    M.push s = M.weight • M.X.L (M.X.L a)

theorem relation (G : M.Geometry j) (g : M.LiftAll j)
    (x z : M.X.V) (c : M.R.V) (y y' : M.X.V) (w : M.R.V)
    (eq : M.cross x z c = (y,y',w)) :
    y = -y' ∧ M.push w = -(M.weight • M.X.L y') := by
  obtain ⟨rfl,rfl,rfl⟩ := (show y = -(M.X.L (x-z) - M.push c) ∧
      y' = M.X.L (x-z) - M.push c ∧ w = -(M.pull (x-z) - M.edge c) from by
    simpa [cross] using eq.symm)
  refine ⟨rfl,?_⟩
  rw [map_neg, map_sub, G.norm, g.edgePush, map_sub M.X.L (M.X.L (x-z)) (M.push c), smul_sub]

theorem descent (G : M.Geometry j) (g : M.LiftAll j) (v : M.Vanish j)
    (y w) (hy : y ∈ M.X.A (j : ℤ)) (hw : w ∈ M.R.A (j : ℤ))
    (eq : M.push w = -(M.weight • M.X.L y)) :
    ∃ t ∈ M.X.A ((j : ℤ) - 2), M.cross t 0 0 = (-y,y,w) := by
  obtain ⟨a,ha,p⟩ := g.highSpread w hw
  have hwa : w = M.pull a := by
    apply sub_eq_zero.mp
    apply G.pushInj
    · exact (M.R.H _).sub_mem (M.R.inside _ hw)
        (G.pullDegree a (M.X.inside _ ha))
    · rw [map_sub, G.norm, p, sub_self]
  have hya : M.X.L (y + M.X.L a) = 0 := by
    apply (smul_eq_zero.mp (show M.weight • M.X.L (y + M.X.L a) = 0 from by
      rw [map_add, smul_add, ← p, eq, add_neg_cancel])).resolve_left
    exact M.nonzero
  have s := M.X.shift _ a ha
  rw [show (j : ℤ) - 2 + 2 = j by omega] at s
  obtain ⟨x,hx,ex⟩ := from_special G v _ ((M.X.A _).add_mem hy s) hya
  have px := restriction_zero G _ hya x (M.X.inside _ hx) ex
  refine ⟨x-a, (M.X.A _).sub_mem hx ha, ?_⟩
  simp [cross, px, ex, hwa]

theorem full_iff (G : M.Geometry j) (g : M.LiftAll j) :
    M.Full j ↔ M.Vanish j := by
  refine ⟨full_to_vanish, ?_⟩
  intro v y _ y' hy' w hw
  rintro ⟨x,_,z,_,c,_,e⟩
  obtain ⟨rfl,eq⟩ := relation G g x z c y y' w e
  obtain ⟨t,ht,et⟩ := descent G g v y' w hy' hw eq
  exact ⟨t,ht,0,(M.X.A _).zero_mem,0,(M.R.A _).zero_mem,et⟩

end DefectStep.Model
