module

public import RankCompetition.TR05.JetClusterEvenFlat
public import RankCompetition.TR05.JetClusterEvenTall

/-! A five-row plan at the upper bound for even middle sizes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace RankCompetition.TR05.Jet.Cluster

theorem even_edge {q : ℕ} (hq : 3 ≤ q) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin 5) T),
      D.Ready (2*q) (2*q+4) (5*q + if 7 ≤ q then 1 else 0) := by
  by_cases h : 7 ≤ q
  · rw [ite_eq_left h]
    let y := (q-3)%2
    let x := (q-3-3*y)/2
    have hy : y ≤ 1 := by dsimp [y];omega
    have he : q = 3+2*x+3*y := by dsimp [x,y];omega
    exact Even.tall_ready h he hy
  rw [ite_eq_right h,add_zero]
  exact Even.flat_ready hq

end RankCompetition.TR05.Jet.Cluster
