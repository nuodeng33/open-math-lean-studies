import PoleLiftCut

namespace PoleLift

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

variable (T : Window A B C)

/-- The lower coefficients of an exact series can be arbitrary. -/
def Highest (d w : ℤ) (t : C) : Prop :=
  ∃ (β : ℤ → B) (N : ℕ), (∀ i > (N:ℤ) + w, β i = 0) ∧
    ∀ i ≥ w, T.u (β i) + T.v (β (i-d)) = if i = w then t else 0

theorem highest_ray {d w : ℤ} (h : 0 < d) {t : C} (g : Highest T d w t) :
    Tail T t := by
  obtain ⟨β,N,u,e⟩ := g
  refine ⟨β (w-d),fun i => β (i*d+w),N+1,?_,?_,?_⟩
  · apply u
    push_cast
    nlinarith [show 0 ≤ (N:ℤ) by omega]
  · intro i _
    have hpos : 0 < ((i:ℤ)+1)*d := mul_pos (by omega) h
    have hn : ((i:ℤ)+1)*d+w ≠ w := by omega
    have k := e (((i:ℤ)+1)*d+w) (by omega)
    rw [ite_eq_right hn,show ((i:ℤ)+1)*d+w-d = i*d+w by ring] at k
    push_cast
    exact k
  · simpa using e w le_rfl

theorem homogeneous_part {d w : ℤ} (h : 0 < d) (t : C) (e : Highest T d w t) :
    ∃ z, T.v z = t :=
  (tail_iff T _).mp (highest_ray T h e)

variable {T} {I L D : Type*} [AddCommGroup L] [AddCommGroup D]
variable (P : Probe T I L D)

theorem leading_transfer {d w : ℤ} (h : 0 < d) (x y : L)
    (e : Highest T d w (P.lifts x - P.lifts y)) : x = y :=
  single_eq P x y (highest_ray T h e)

theorem first_two_hypotheses :
    orderBound 2 5 3 = 2 ∧ first (fun _ => 1) ≠ 0 ∧ first bval = 0 ∧
    ∀ a b c : ℚ, square_test (fun x => a*x^2 + b*x + c) (fun x => 2*a*x+b) = 0 :=
  ⟨threshold _ _ _ (by decide) rfl,equal_degree⟩

end PoleLift
