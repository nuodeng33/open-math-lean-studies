module

public import RankCompetition.TR05.JetClusterEdgeEvenData

/-! A block crossing a high row has at least two entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace RankCompetition.TR05.Jet.Cluster.EdgeEven.Limits

variable {A q s : ℕ} (H : Limits A q s)

theorem shape (e : Fin A × Fin 4) (he : 0 < (H.data e).count) :
    (H.data e).src = e.1 ∧ 0 < (H.data e).n ∧ (H.data e).n ≤ 3 ∧
    ((H.data e).n = 1 → 2*s ≤ e.1.val) ∧
    (1 < (H.data e).n → e.1.val < 2*s ∧
      ((H.data e).dst = H.target e.1 ∨ (H.data e).dst = H.root ∧ high s e.1 = 1)) := by
  obtain ⟨i,j⟩ := e
  fin_cases j
  · simp [data,singles] at he
    simp [data]
    split at he <;> omega
  · simp [data,high] at he
    simp [data,high]
    split at he
    · rename_i h
      exact ⟨h.1,Or.inr h⟩
    omega
  · by_cases hi : i.val < 2*s
    · simp [data,hi]
    simp [data,pairs,bulk,triples,hi] at he
  by_cases hi : i.val < 2*s
  · simp [data,hi]
  simp [data,triples,hi] at he

theorem item (e : Fin A × Fin 4) (he : 0 < (H.data e).count) :
    0 < (H.data e).n ∧
    size q s (H.data e).src + 1 ≤ 2*q-size q s (cycle A (H.data e).src)+(H.data e).n ∧
    (1 < (H.data e).n → (H.data e).dst ≠ (H.data e).src ∧
      (H.data e).dst ≠ cycle A (H.data e).src ∧
      (H.data e).n + size q s ((cycle A).symm (H.data e).dst) + size q s (H.data e).dst ≤
        2*q+A-1) := by
  obtain ⟨hs,hp,hm,hl,hr⟩ := H.shape e he
  rw [hs]
  refine ⟨hp,?_,?_⟩
  · unfold size
    by_cases hi : e.1.val < 2*s
    · have := (H.active e.1 hi).1
      omega
    obtain ⟨h₁,h₂⟩ := passive e.1 (le_of_not_gt hi)
    omega
  intro hn
  obtain ⟨hi,hj⟩ := hr hn
  obtain ⟨_,h₁,h₂⟩ := H.active e.1 hi
  have h₃ : (H.data e).dst.val > 2*s ∨ ((H.data e).dst.val = 0 ∧ 0 < e.1.val) := by
    rcases hj with hj | ⟨hj,hu⟩
    · left
      rw [hj]
      simp only [target,ite_eq_left hi]
      omega
    refine Or.inr ⟨by rw [hj];rfl,?_⟩
    unfold high at hu
    split at hu <;> omega
  refine ⟨fun h => ?_, fun h => ?_, ?_⟩
  · have := congrArg Fin.val h
    omega
  · have := congrArg Fin.val h
    omega
  have := H.rows
  have := high_cases s ((cycle A).symm (H.data e).dst)
  have := high_cases s (H.data e).dst
  unfold size
  omega

end RankCompetition.TR05.Jet.Cluster.EdgeEven.Limits
