import MoCube

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {A B : I → I → ℤ} {J h r : ℤ}
  {x y c : I → ℤ} {v : ℤ}

theorem parity (H : Rows A B h J) (E : AllTypes A B r) (i : I) :
    (J + 2) % 4 = (2 * h * Fintype.card I) % 4 := by
  have h₀ : 4 ∣ (J + 2 - 2*h*Fintype.card I) := by
    conv =>
      rhs; lhs
      rw [← H.2.1 i, ← tight H E i, ← sum_add_distrib]
    rw [show 2 * h * Fintype.card I = ∑ _ : I, 2 * h by simp [mul_comm],
        ← sum_sub_distrib]
    apply dvd_sum
    intro j _
    have a := H.1 i j
    rw [abs_eq_max_neg]
    omega
  omega

theorem upper (H : Rows A B h J) (E : AllTypes A B r) (i : I) :
    |J| + 2 ≤ 2*h*Fintype.card I := by
  conv => lhs; rw [← H.2.1 i, ← tight H E i]
  rw [show 2 * h * Fintype.card I = ∑ _ : I, 2 * h by simp [mul_comm]]
  have b := abs_sum_le_sum_abs (fun j => A i j + B i j) univ
  refine le_trans (add_le_add_left b _) ?_
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  have a := H.1 i j
  simp only [abs_le] at a
  simp only [abs_eq_max_neg]
  omega

def window (m t r : ℤ) : Prop :=
  1 ≤ t ∧ t ≤ r ∧ t < m ∧ t % 2 = (m-1) % 2

theorem necessary [Nonempty I] (H : Rows A B h J) (E : AllTypes A B r) :
    window (h*Fintype.card I) (|J|/2) r := by
  obtain ⟨i⟩ := ‹Nonempty I›
  have u := upper H E i
  have p := parity H E i
  obtain ⟨x,y,v,b,g⟩ := E _ (label_sgn fun _ => true)
  have q := fixed_signs H g (label_sgn _) i
  have z := H.2.2.1
  rw [mul_assoc] at u p
  simp only [window,abs_eq_max_neg] at *
  omega

end SignalPair
