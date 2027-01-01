import JetSquareGlobal

namespace JetSquare

theorem obstruction {d E A e k v : ℕ} (he : 0 < E) (ha : A ≤ d*E)
    (hi : e*E ≤ A^2) (hv : 2 ≤ v)
    (h : ∀ j : ℕ, 0 < j → staircase v ((k+v+1)*j) ≤ e*j) :
    2*(k+3) ≤ d^2*E := by
  have upper := degree_bound d E A e he ha hi
  have lower := intersection k v e h
  nlinarith

theorem regular {d E k : ℕ} (he : 0 < E) (small : d^2*E < 2*(k+3)) :
    ¬ ∃ A e v : ℕ, A ≤ d*E ∧ e*E ≤ A^2 ∧ 2 ≤ v ∧
      ∀ j : ℕ, 0 < j → staircase v ((k+v+1)*j) ≤ e*j := by
  rintro ⟨A,e,v,ha,hi,hv,h⟩
  exact Nat.not_lt_of_ge (obstruction he ha hi hv h) small

end JetSquare
