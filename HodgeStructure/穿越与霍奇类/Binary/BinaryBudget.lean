import BinaryBins

namespace Binary
variable {I : Type} [Fintype I] {u v : I → ℕ} {q B N : ℕ}

/-- A common diagonal is handled by independent two-slot pairings.
    At most N further pieces are allowed, with empty pieces for padding. -/
def budget (q B N : ℕ) (u v : I → ℕ) : Prop :=
  ∃ (m : I → ℕ) (x y : Fin N → I → ℕ),
    (∀ t, valid q (x t) (y t)) ∧
    (∀ t, (∑ i, x t i) + (∑ i, y t i) ≤ B) ∧
    (∀ i, m i + (∑ t, x t i) = u i) ∧ (∀ i, m i + (∑ t, y t i) = v i)

theorem overlay (m : I → ℕ) : valid q m m :=
  ⟨fun _ => Nat.ModEq.refl _,rfl⟩

theorem lower (hq : 0 < q) (h : valid q u v) (hb : budget q B N u v) :
    load q u v ≤ N * (B / (2*q)) := by
  obtain ⟨m,x,y,hs,hw,hx,hy⟩ := hb
  let a := Sum.elim (fun _ : Unit => m) x
  let b := Sum.elim (fun _ : Unit => m) y
  have hh : ∀ j, valid q (a j) (b j) :=
    fun j => Sum.rec (fun _ => overlay m) hs j
  have ha : ∀ i, ∑ j, a j i = u i := by
    intro i
    simpa [a,Fintype.sum_sum_type] using hx i
  have hb' : ∀ i, ∑ j, b j i = v i := by
    intro i
    simpa [b,Fintype.sum_sum_type] using hy i
  have H := charge_bound hq h hh ha hb'
  simp [a,b,Fintype.sum_sum_type,no_charge] at H
  apply H.trans
  have hl (t : Fin N) : load q (x t) (y t) ≤ B / (2*q) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < 2*q)).mpr
    rw [mul_comm]
    exact le_trans (charge_fit (hs t)) (hw t)
  simpa using Finset.sum_le_sum (s:=Finset.univ) (fun t _ => hl t)

theorem upper (hq : 0 < q) (h : valid q u v)
    (hn : load q u v ≤ N * (B / (2*q))) : budget q B N u v := by
  classical
  obtain ⟨e⟩ := distribute (r:=excess q u v) hn
  obtain ⟨a⟩ := volume_matching hq h
  let f (x : UnitsOf (excess q u v)) := x.1
  let g (x : UnitsOf (excess q u v)) := (a x).1
  refine ⟨fun i => min (u i) (v i),fun t i => q * row e f t i,
    fun t i => q * row e g t i,fun t => same_bins e f g t q,
    fun t => le_trans (bins_width e f g t q) (Nat.mul_div_le ..),?_,?_⟩
  · intro i
    have hr : (∑ t, row e f t i) = excess q u v i :=
      read_bins e (Equiv.refl _) i
    rw [← Finset.mul_sum,hr]
    exact (count_at h i).symm
  · intro i
    have hr : (∑ t, row e g t i) = excess q v u i := read_bins e a i
    rw [← Finset.mul_sum,hr]
    simpa only [min_comm (v i) (u i)] using (count_at (shared h) i).symm

theorem exact_number (hq : 0 < q) (h : valid q u v) :
    budget q B N u v ↔ load q u v ≤ N * (B / (2*q)) :=
  ⟨lower hq h,upper hq h⟩

end Binary
