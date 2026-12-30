import KSFinalHdLower

namespace KSFinal
namespace OneDet

variable {R : Type*} [CommRing R]
variable {d : ℕ}

theorem divided_all (h : ℕ → R) (hc : Controls h d)
    (q : Fin (d+1) → R) (hq : q (Fin.last d) = 1)
    (he : ∀ i, read h q d ∣ read h q i)
    (f g : Fin (d+1) → ℕ) :
    leading h d * read h q d ∣ (minor h f g).det := by
  generalize hgt : (∑ i, g i) = w
  induction w using Nat.strong_induction_on generalizing g with
  | ind w ih =>
    by_cases hs : ∀ j, g j < d
    · rw [all_short h f g hs]
      exact dvd_zero _
    push Not at hs
    obtain ⟨j,hj⟩ := hs
    refine lower_step h hc f g q hq he j (g j - d) (Nat.sub_add_cancel hj).symm ?_
    intro k
    exact ih _ ((sum_update_lt g j (show g j - d + k.val < g j by omega)).trans_eq hgt) _ rfl

variable [Algebra ℚ R] [IsDomain R]

theorem next_control (D : Derivation ℚ R R) (hp : Preserves D)
    (h : ℕ → R) (hd : TaylorRule D h) (hc : Controls h d) :
    Controls h (d+1) := by
  intro f g
  by_cases h0 : leading h d = 0
  · have hb := minor_dvd h hc f g
    rw [h0, zero_dvd_iff] at hb
    rw [hb]
    exact dvd_zero _
  obtain ⟨q,hq,hz,he⟩ := normalise h hc h0
  rw [he]
  exact divided_all h hc q hq (fun i => (propagate D hp h hd q hq hz i).1) f g

/-- A single leading determinant generates the ideal of all minors of its
order, without loss of any coefficient. -/
theorem principal (D : Derivation ℚ R R) (hp : Preserves D)
    (h : ℕ → R) (hd : TaylorRule D h) (d : ℕ) : Controls h d := by
  induction d with
  | zero =>
    intro f g
    rw [start]
    exact one_dvd _
  | succ d ih => exact next_control D hp h hd ih

theorem simultaneous (D : Derivation ℚ R R) (hp : Preserves D)
    (h : ℕ → R) (hd : TaylorRule D h) (d : ℕ) (c : R) :
    c ∣ leading h d ↔ ∀ f g : Fin d → ℕ, c ∣ (minor h f g).det :=
  ⟨fun e f g => e.trans (principal D hp h hd d f g),
   fun u => u (fun i => i.val) (fun i => i.val)⟩

end OneDet
end KSFinal
