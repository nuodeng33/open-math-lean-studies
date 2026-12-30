import KSFinalHdRecursion

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

variable [Algebra ℚ R] [IsDomain R]

theorem next_multiple (D : Derivation ℚ R R) (hp : Preserves D) (h : ℕ → R)
    (hd : TaylorRule D h) (d : ℕ) : leading h d ∣ leading h (d+1) :=
  minor_dvd h (principal D hp h hd d) (fun i => i.val) (fun j => j.val)

theorem fit_test (D : Derivation ℚ R R) (hp : Preserves D) (h : ℕ → R)
    (hd : TaylorRule D h) (d : ℕ) (a : R) :
    Fits h d a ↔ leading h d * a ∣ leading h (d+1) := by
  induction d with
  | zero => exact at_live D hp h hd 0 (by rw [start]; exact one_ne_zero) _
  | succ d ih =>
    by_cases hz : leading h (d+1) = 0
    · have he := next_multiple D hp h hd (d+1)
      rw [hz, zero_dvd_iff] at he
      have hf := ih.mpr (by rw [hz]; exact dvd_zero _)
      rw [he]
      exact ⟨fun _ => dvd_zero _, fun _ => enlarge h a hf⟩
    · exact at_live D hp h hd _ hz _

theorem convex (D : Derivation ℚ R R) (hp : Preserves D) (h : ℕ → R)
    (hd : TaylorRule D h) (d : ℕ) :
    (leading h (d+1)) ^ 2 ∣ leading h d * leading h (d+2) := by
  obtain ⟨b,hb⟩ := next_multiple D hp h hd d
  have hf := (fit_test D hp h hd d b).mpr (by rw [hb])
  have hm := (fit_test D hp h hd (d+1) b).mp (enlarge h b hf)
  obtain ⟨c,hc⟩ := hm
  exact ⟨c, by rw [hc, hb]; ring⟩

theorem exact_order_step (D : Derivation ℚ R R) (hp : Preserves D) (h : ℕ → R)
    (hd : TaylorRule D h) (d : ℕ) :
    ∃ b : R, leading h (d+1) = leading h d * b ∧
      ∀ a : R, Fits h d a ↔ a ∣ b := by
  by_cases hz : leading h d = 0
  · have he := next_multiple D hp h hd d
    rw [hz, zero_dvd_iff] at he
    exact ⟨0, by rw [he, mul_zero], fun a => by rw [fit_test D hp h hd, he]; simp⟩
  obtain ⟨b,hb⟩ := next_multiple D hp h hd d
  exact ⟨b, hb, fun a => by rw [fit_test D hp h hd, hb, mul_dvd_mul_iff_left hz]⟩

end OneDet
end KSFinal
