import RailBound

namespace QuiverTransport
open Module Finset
noncomputable section

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {J : Type*} [Fintype J] {S : Submodule K (J → V)} {n j : ℕ} {U : Submodule K V}

theorem count_top_max (S : Submodule K (J → V)) (U : Submodule K V) :
    countAt S U ≤ countAt S ⊤ := by
  rw [countAt_top]
  exact Submodule.finrank_mono inf_le_left

theorem first_contains (hd : finrank K V ≤ n) (h : Wins n (countAt S) width 0 U) :
    S ≤ copies J U := by
  have he := (ends (fun v => v.finrank_le.trans hd) h ⊤).1
  simp only [line, Nat.cast_zero, zero_mul, sub_zero,countAt_top] at he
  have hv : width S ≤ countAt S U := by
    exact_mod_cast le_of_mul_le_mul_left he (by positivity)
  exact inf_eq_left.mp (Submodule.eq_of_le_of_finrank_le inf_le_left hv)

theorem last_inside (hd : finrank K V ≤ n)
    (hj : j+1 = Fintype.card J * n.factorial) (h : Wins n (countAt S) width j U) :
    copies J U ≤ S := by
  have he := (ends (fun v => v.finrank_le.trans hd) h ⊥).2.1
  have hb : width (⊥ : Submodule K V) = 0 := by simp [width]
  rw [hj] at he
  simp only [line,countAt_bot,hb,Nat.cast_zero,mul_zero,sub_zero,Nat.cast_mul] at he
  have hv : Fintype.card J * width U ≤ countAt S U := by
    have hg : (n.factorial : ℤ) * (Fintype.card J * (width U : ℤ)) ≤
        (n.factorial : ℤ) * countAt S U := by linarith only [he]
    exact_mod_cast le_of_mul_le_mul_left hg (by positivity)
  rw [← width_copies (J := J)] at hv
  exact inf_eq_right.mp (Submodule.eq_of_le_of_finrank_le inf_le_right hv)

theorem descending (hd : finrank K V ≤ n) {u : ℕ → Submodule K V}
    (hw : ∀ j, Wins n (countAt S) width j (u j)) : Antitone u := by
  intro x y hxy
  have hm := descend_arrow (measured_id (S := S)) hd hxy (hw y) (hw x)
  simpa using hm

theorem count_formula (hd : finrank K V ≤ n) {u : ℕ → Submodule K V}
    (hw : ∀ j, Wins n (countAt S) width j (u j)) :
    ∑ j ∈ range (Fintype.card J * n.factorial), width (u j) = n.factorial * width S := by
  have h := integral (fun v => v.finrank_le.trans hd) (count_top_max S)
    (countAt_bot S) (by simp [width]) (countAt_bound S) hw
  rw [countAt_top] at h
  exact h

end
end QuiverTransport
