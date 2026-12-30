import SlotPlanOptimal

namespace SlotPlan

def Necessary (r : Row) (m n : ℤ) : Prop :=
   r.u+r.v-m ≤ n ∧ r.u+r.v+mag (2*r.c+r.u-r.v) ≤ 2*n

theorem by_counts (r : Row) {m edge plus minus ell : ℤ}
    (large : r.u+r.v ≤ 2*edge+plus+minus)
    (used : r.u+r.v ≤ edge+plus+minus+m) (hp : 0 ≤ ell)
    (charge : mag (2*r.c+r.u-r.v) ≤ plus+minus+2*ell) :
    Necessary r m (edge+plus+minus+ell) := by
  unfold Necessary
  omega

theorem row_cost {r s : Row} {m n : ℤ} (hc : s.c = r.c)
    (hu : s.u+m = r.u) (hv : s.v+m = r.v) :
    Necessary r m n ↔ r.u+r.v+lo s-m ≤ n := by
  unfold Necessary lo mag
  omega

inductive Count : List Row → List Row → ℤ → ℤ → Prop where
 | nil (n : ℤ) (h : 0 ≤ n) : Count [] [] 0 n
 | add {r s : Row} {rs ss : List Row} {t k d n : ℤ} (e : s.c = r.c)
     (u : s.u+t = r.u) (v : s.v+t = r.v) (ht : 0 ≤ t)
     (cost : Necessary r t d) (h : Count rs ss k n) :
     Count (r::rs) (s::ss) (t+k) (d+n)

theorem lower {rs ss : List Row} {t n : ℤ} (h : Count rs ss t n) :
    Pairing rs ss t ∧ width rs + tot lo ss - t ≤ n := by
  unfold width
  induction h with
  | nil n g => exact ⟨.nil,by simp [tot,g]⟩
  | @add r s rs ss t k d n e u v ht cost _ ih =>
    have f := (row_cost e u v).mp cost
    refine ⟨Pairing.add e u v ht ih.1,?_⟩
    simp only [tot]
    omega

theorem optimal {rs ss : List Row} {t a n : ℤ} (h : Count rs ss t n)
    (weight : level rs a ≤ n) (sign : n % 2 = level rs a % 2) :
    ∃ d, t+d ≤ n ∧ Cost ss (a+t) d := by
  obtain ⟨p,k⟩ := lower h
  have z := formula p a
  refine ⟨width ss + value ss (a+t),?_,?_⟩
  · unfold level at *
    omega
  · unfold Cost
    rw [show width ss + value ss (a+t) - width ss = value ss (a+t) by omega]
    exact realized _ _

end SlotPlan
