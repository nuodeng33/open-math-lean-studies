import HyperEqual
import HyperFirst
import HyperLast
import HyperTop
import Mathlib.Tactic.IntervalCases

namespace HyperModel

theorem witnesses (m : ℕ) (lo : 2 ≤ m) (hi : m ≤ 18) :
    ∃ (b : Fin m → Vec) (l : Fin m → Probe), Valid b l := by
  interval_cases m
  · exact ⟨_,_,verified2⟩
  · exact ⟨_,_,verified3⟩
  · exact ⟨_,_,verified4⟩
  · exact ⟨_,_,verified5⟩
  · exact ⟨_,_,verified6⟩
  · exact ⟨_,_,verified7⟩
  · exact ⟨_,_,verified8⟩
  · exact ⟨_,_,verified9⟩
  · exact ⟨_,_,verified10⟩
  · exact ⟨_,_,verified11⟩
  · exact ⟨_,_,verified12⟩
  · exact ⟨_,_,verified13⟩
  · exact ⟨_,_,verified14⟩
  · exact ⟨_,_,verified15⟩
  · exact ⟨_,_,verified16⟩
  · exact ⟨_,_,verified17⟩
  · exact ⟨_,_,verified18⟩

theorem positions (k : ℕ) (lo : 3 ≤ k) (hi : k ≤ 19) :
    ∃ b : Fin (k-1) → Vec,
      (∀ i, quad (b i) = 1) ∧ (∀ t, quad (last b t) = 1) ∧
      (∀ t a z, quad (evaluate b t a z) = quad (evaluate b 0 a z)) ∧
      ∀ n : ℤ,
        (∀ a z, (∀ j, n ∣ evaluate b 1 a z j) ↔ (∀ i, n ∣ a i) ∧ n ∣ z) ∧
        (∀ a z, (∀ j, n ∣ evaluate b 0 a z j) ↔ ∀ i, n ∣ a i-z) ∧
        (∀ a z, n ∣ z ∨ (∃ i, n ∣ a i) →
          ((∀ j, n ∣ evaluate b 0 a z j) ↔ (∀ j, n ∣ evaluate b 1 a z j))) ∧
        (¬n ∣ 1 →
          (∀ j, n ∣ evaluate b 0 (fun _ => 1) 1 j) ∧
          ¬(∀ j, n ∣ evaluate b 1 (fun _ => 1) 1 j)) := by
  obtain ⟨b,l,h⟩ := witnesses (k-1) (by omega) (by omega)
  exact ⟨b,fun i => (h.1 i).1,quad_last h,quad_evaluate h,
    fun _ => ⟨free h,closed h,proper h,full h⟩⟩

end HyperModel
