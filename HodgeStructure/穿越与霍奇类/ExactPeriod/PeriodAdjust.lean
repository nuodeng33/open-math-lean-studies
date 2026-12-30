import PeriodSheet

namespace Period
variable {p : ℕ} [hp : Fact p.Prime]
variable {a j : ℕ} {q z k n : ℤ}
variable {V : Type*} {Q : Form V} {u v : V}

variable {t : ℤ}

omit hp in
theorem refine_once (h : solves Q p t (a+1)) : solves Q p t (a+2) := by
  obtain ⟨x,y,⟨i,hi⟩,j,hj⟩ := h
  let l := -(p:ℤ)^(a+1)*i
  refine ⟨Q.move x y l,y,⟨-i*j+(p:ℤ)^a*i^2*Q.norm y,?_⟩,
     ⟨j-2*(p:ℤ)^a*i*Q.norm y,?_⟩⟩
  · rw [Q.step]
    unfold l
    rw [pow_succ (p:ℤ) (a+1),pow_succ]
    rw [pow_succ] at hi
    linear_combination hi - (p:ℤ)^a*p*i*hj
  · rw [Q.spur]
    unfold l
    rw [pow_succ]
    linear_combination hj

omit hp in
theorem flexible (h : basis Q p) (t : ℤ) (i : ℕ) : solves Q p t (i+1) := by
  induction i with
  | zero => exact linear h t
  | succ i ih => exact refine_once ih

theorem unit_pair (g : (p:ℤ) ∣ Q.pair u v-1) : ¬ (p:ℤ) ∣ Q.pair u v := by
  intro h
  have a := dvd_sub h g
  rw [sub_sub_cancel] at a
  have e : p ∣ 1 := by exact_mod_cast a
  exact hp.out.ne_one (Nat.eq_one_of_dvd_one e)

end Period
