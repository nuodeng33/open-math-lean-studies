import HpFive

namespace HiggsPower

theorem large (d : ℕ) (h : 48 ≤ d) : Hole d := by
  by_cases e : d%6 = 0
  · have hh : d = 6*(d/6) := by omega
    exact hh.symm ▸ six (d/6) (by omega)
  by_cases f : d%5 = 0
  · have hh : d = 5*(d/5) := by omega
    exact hh.symm ▸ five (d/5) (by omega)
  have z : ∃ j m : ℕ, 1 ≤ m ∧ m ≤ 3 ∧ (m=2 → d%2≠0) ∧ (m=3 → d%3≠0) ∧
                      (d+m=5*j ∨ 5*j+m=d) := by
    have cases5 : d%5=1 ∨ d%5=2 ∨ d%5=3 ∨ d%5=4 := by omega
    rcases cases5 with r | r | r | r
    · exact ⟨d/5,1,by omega⟩
    · by_cases u : d%2=0
      · exact ⟨d/5+1,3,by omega⟩
      · exact ⟨d/5,2,by omega⟩
    · by_cases u : d%2=0
      · exact ⟨d/5,3,by omega⟩
      · exact ⟨d/5+1,2,by omega⟩
    · exact ⟨d/5+1,1,by omega⟩
  obtain ⟨j,m,a,b,c,r,s⟩ := z
  exact ⟨j,by omega,by omega,step d j m a b c r s⟩

end HiggsPower
