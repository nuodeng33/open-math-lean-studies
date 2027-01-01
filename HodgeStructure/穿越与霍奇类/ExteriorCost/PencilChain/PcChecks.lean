import PcColumns

namespace PencilChain
variable {V H J : Type} {K : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {P : ℕ → Module.End K V} {U : ℕ → V →ₗ[K] H}
variable {T : ℕ → H →ₗ[K] V} {R : ℕ → Module.End K V}

theorem exact_chart (h : Chart P U T R) : Exact P U (diff P T) := by
  intro i v a
  constructor
  · intro z
    obtain ⟨c,e⟩ := h.eqn i v
    have c0 : c = 0 := by
      apply h.away i
      intro j hi hk
      have d := e j
      rw [z,map_zero,insert,ite_eq_right (fun e => e.elim hi hk),zero_add] at d
      exact d.symm
    have d := e i
    rw [z,map_zero,insert,ite_eq_left (Or.inl rfl),c0,map_zero,add_zero,a] at d
    exact d.symm
  · obtain ⟨x,c,p,q⟩ := h.fill i v a
    refine ⟨x,?_⟩
    rw [read,p,q,map_add,h.cob,a,add_sub_cancel_right]

theorem send (h : Chart P U T R) (i j : ℕ) (v : V) :
    diff P T j (U i v) =
      P j (insert i j (P i v)) - P j (insert i (j+1) (P i v)) := by
  obtain ⟨c,e⟩ := h.eqn i v
  rw [read,e j,e (j+1),map_add,map_add,h.cob,add_sub_add_right_eq_sub]

end PencilChain
