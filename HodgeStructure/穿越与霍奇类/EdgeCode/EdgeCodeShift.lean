import EdgeCodeThreshold
import Mathlib.Algebra.BigOperators.Fin

namespace EdgeCode

def pad (m t : ℕ) : Prop :=
  ∃ f : Fin m → ℕ, (∀ i, f i ≤ 3) ∧ ∑ i, f i = t

theorem pad_max {m t : ℕ} (h : pad m t) : t ≤ 3 * m := by
  obtain ⟨f,hf,rfl⟩ := h
  calc
    _ ≤ ∑ _ : Fin m, (3 : ℕ) := Finset.sum_le_sum fun i _ => hf i
    _ = _ := by simp [mul_comm]

theorem pad_all {m t : ℕ} (h : t ≤ 3 * m) : pad m t := by
  induction m generalizing t with
  | zero =>
    have ht : t = 0 := by omega
    exact ⟨fun _ => 0, by simp, by simp [ht]⟩
  | succ m ih =>
    obtain ⟨f,hf,hf'⟩ := ih (t := t - 3) (by omega)
    refine ⟨Fin.cons (min t 3) f, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · simpa using hf j
    · rw [Fin.sum_univ_succ]
      simpa [hf'] using (show min t 3 + (t-3) = t by omega)

def fits (l m u : ℕ) : Prop :=
  l ≤ m ∧ ∃ t, pad (m-l) t ∧ 2*u = 3*l + 2*t

theorem endpoints {l m u : ℕ} (h : fits l m u) :
    3*l ≤ 2*u ∧ 2*u + 3*l ≤ 6*m := by
  obtain ⟨hl,t,hp,he⟩ := h
  have := pad_max hp
  omega

theorem all_degrees {l m u : ℕ} (he : Even l) (hl : l ≤ m)
    (ha : 3*l ≤ 2*u) (hb : 2*u + 3*l ≤ 6*m) : fits l m u := by
  obtain ⟨k,hk⟩ := he
  exact ⟨hl,u-3*k,pad_all (by omega),by omega⟩

end EdgeCode
