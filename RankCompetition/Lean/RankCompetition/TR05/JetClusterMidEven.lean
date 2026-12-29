module

public import RankCompetition.TR05.JetClusterMidEvenBuild
public import RankCompetition.TR05.JetClusterMidEvenDigits
public import RankCompetition.TR05.JetClusterMidEvenTwo
public import RankCompetition.TR05.JetClusterMidEvenThree
public import RankCompetition.TR05.JetClusterMidEvenFour
public import RankCompetition.TR05.JetClusterEdgeEven

/-! The first width outside the triangle, for all even middle sizes at least 84. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace RankCompetition.TR05.Jet.Cluster

open MidEven

theorem edge_mid_even {A q s : ℕ} (ha : 6 ≤ A) (hab : A ≤ 2*q) (hq : 42 ≤ q)
    (hs : s=A*(2*q)*(2*q+A-1)/(2*q+(2*q+A-1)+(A-2)) - A*q) :
    ∃ (T : Type) (_ : Fintype T) (D : Plan (Fin A) T),
      D.Ready (2*q) (2*q+A-1) (A*q+s) := by
  obtain ⟨hp,hl,_⟩ := digits ha hq hs
  by_cases ho : 3*A ≤ q
  · exact edge_even_three ha ho hp hl
  have H := make_range ha hab hq hs (lt_of_not_ge ho)
  obtain ⟨b⟩ := H.high
  by_cases h₁ : A < 5*s
  · obtain ⟨p⟩ := H.shared h₁
    exact (show Model A q s 1 from ⟨H,b,p,by omega⟩).ready
  by_cases h₂ : A < 6*s
  · obtain ⟨p⟩ := H.pack2 (by omega) h₂
    exact (show Model A q s 2 from ⟨H,b,p,by omega⟩).ready
  by_cases h₃ : A < 7*s
  · obtain ⟨p⟩ := H.pack3 (by omega) h₃
    exact (show Model A q s 3 from ⟨H,b,p,by omega⟩).ready
  obtain ⟨p⟩ := H.pack4 (by omega)
  exact (show Model A q s 4 from ⟨H,b,p,by omega⟩).ready

end RankCompetition.TR05.Jet.Cluster
