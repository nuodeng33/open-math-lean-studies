import PcFamily

namespace FermatPrice

open Finset

variable {κ : Type*} [Fintype κ]

theorem remove (b y : κ → ℕ) [DecidableEq κ] (j : κ) (hj : 0 < y j) :
    dot b y = dot b (fun i => y i - if i = j then 1 else 0) + b j := by
  have h : b j = ∑ i, if i = j then b i else 0 := by simp
  unfold dot
  conv_rhs => rhs; rw [h]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  by_cases eq : i = j
  · subst i
    simp
    rw [← Nat.mul_succ, show (y j - 1).succ = y j by omega]
  · simp [eq]

theorem bellman (a w : κ → ℕ) (P : ℕ → ℕ) {m : ℕ} (mp : 0 < m)
    (start : ∀ i, P (a i % m) ≤ w i)
    (step : ∀ i, ∀ r : Fin m, P ((r.val + a i) % m) ≤ P r + w i)
    (y : κ → ℕ) (ne : ∃ j, 0 < y j) : P (dot a y % m) ≤ dot w y := by
  classical
  induction y using WellFounded.induction (measure (dot (fun _ => 1 : κ → ℕ))).wf with
  | h y ih =>
    obtain ⟨j,hj⟩ := ne
    let z := fun i => y i - if i = j then 1 else 0
    have h (b : κ → ℕ) : dot b y = dot b z + b j := remove b y j hj
    rw [h a,h w]
    by_cases ne' : ∃ i, 0 < z i
    · have lo : dot (fun _ => 1) z < dot (fun _ => 1) y := by
        rw [h]
        exact Nat.lt_succ_self _
      have prev := ih z lo ne'
      have st := step j ⟨dot a z % m, Nat.mod_lt _ mp⟩
      simp only [Nat.mod_add_mod] at st
      exact st.trans (Nat.add_le_add_right prev _)
    · have zero : ∀ j, z j = 0 := by
        intro i
        exact Nat.eq_zero_of_not_pos (fun ht => ne' ⟨i,ht⟩)
      simpa [dot, zero] using start j

theorem bound (a w : κ → ℕ) (P : ℕ → ℕ) {m d : ℕ} (mp : 0 < m)
    (cost : d ≤ P 0)
    (start : ∀ i, P (a i % m) ≤ w i)
    (step : ∀ i, ∀ r : Fin m, P ((r.val + a i) % m) ≤ P r + w i)
    (y : κ → ℕ) (ne : ∃ j, 0 < y j) (ann : m ∣ dot a y) : d ≤ dot w y := by
  have h := bellman a w P mp start step y ne
  rw [Nat.mod_eq_zero_of_dvd ann] at h
  exact cost.trans h

end FermatPrice
