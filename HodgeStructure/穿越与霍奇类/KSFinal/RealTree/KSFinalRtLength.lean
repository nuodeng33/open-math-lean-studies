import KSFinalRtCharge

namespace KSFinal
namespace RealTree

open RealPairs

/-- Orient the two rails of the doubled path in opposite directions.
Position zero is the first end and position n+1 the last end. -/
def Closed (n : ℕ) (a b : ℕ → Par) : Prop :=
  a 0 = b 0 ∧ ∀ i ≤ n, a (i+1) + b i = 0 ∧ b (i+1) + a i = 0

theorem path_constant {n : ℕ} {a b : ℕ → Par} (h : Closed n a b) :
    ∀ i ≤ n+1, a i = a 0 ∧ b i = a 0 := by
  intro i hi
  induction i with
  | zero => exact ⟨rfl,h.1.symm⟩
  | succ i ih =>
    obtain ⟨ha,hb⟩ := ih (by omega)
    obtain ⟨p,q⟩ := h.2 i (by omega)
    rw [← neg_eq_iff_add_eq_zero, neg_self] at p q
    exact ⟨p.trans hb,q.trans ha⟩

theorem no_proper (n : ℕ) (a b : ℕ → Par) (h : Closed n a b) :
    (∀ i ≤ n+1, a i = 0 ∧ b i = 0) ∨
    (∀ i ≤ n+1, a i = 1 ∧ b i = 1) := by
  have alt : ∀ z : Par, z = 0 ∨ z = 1 := by decide
  rcases alt (a 0) with e|e
  · left; exact fun i hi => by simpa [e] using path_constant h i hi
  right; exact fun i hi => by simpa [e] using path_constant h i hi

/-- Every paid input is assigned to a single edge and may have
either parity on that edge. -/
def supplies {n m : ℕ} (edge : Fin m → Fin n) (sign : Fin m → Par) : Prop :=
  ∀ i, (∑ k, if edge k = i then sign k else 0) = 1

theorem length_lower {n m : ℕ} {edge : Fin m → Fin n} {sign : Fin m → Par}
    (h : supplies edge sign) : n ≤ m := by
  have onto : Function.Surjective edge := by
    intro i
    by_contra! bad
    have := h i
    simp [bad] at this
  simpa using Fintype.card_le_of_surjective _ onto

theorem length_exact (n : ℕ) :
    supplies (id : Fin n → Fin n) (fun _ => 1) ∧
    ∀ m (e : Fin m → Fin n) (s : Fin m → Par), supplies e s → n ≤ m := by
  constructor
  · intro i; simp
  · exact fun _ _ _ p => length_lower p

end RealTree
end KSFinal
