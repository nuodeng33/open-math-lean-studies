import BoundedAlignment.Moves

namespace BoundedAlignment

theorem insert_perm (x : Nat) (as : List Nat) : (insertNat x as).Perm (x::as) := by
  induction as with
  | nil => exact .refl _
  | cons y ys ih =>
    simp only [insertNat]
    split
    · exact .refl _
    · exact (ih.cons y).trans (.swap x y ys)

theorem reorder (as : List Nat) : (as.foldr insertNat []).Perm as := by
  induction as with
  | nil => exact .refl _
  | cons x xs ih => exact (insert_perm x _).trans (ih.cons x)

theorem repr_perm {w : Word} {m : Nat} {a b c d : Int} (h : repr w m a b c d) :
    let t := m/w.1
    w.1 ∣ m ∧
    [t*w.2.1,t*w.2.2.1,t*w.2.2.2.1,t*w.2.2.2.2].Perm
      ([a,b,c,d].map (fun j => (j%(m:Int)).toNat)) := by
  simp only [repr, Bool.and_eq_true, beq_iff_eq] at h
  refine ⟨Nat.dvd_of_mod_eq_zero h.1, ?_⟩
  rw [h.2]
  exact reorder _

/-- Riemann-Hurwitz and space for three marked points outside the ordinary preimages. -/
theorem branch_count (s d u : Nat)
    (rh : 3+u+2*d = s*d+2) (room : 2*u+d+(3-d) ≤ s*d) :
    s=3 ∧ u+1=d := by
  have t : s=3 := by
    by_cases h : s ≤ 2
    · have := Nat.mul_le_mul_right d h
      omega
    by_cases k : 4 ≤ s
    · have := Nat.mul_le_mul_right d k
      omega
    omega
  subst s
  omega

theorem two_fibers (d k l u v : Nat) (hu : 0 < u) (hv : 0 < v)
    (hk : 2 ≤ k) (hkl : k ≤ l) (h0 : u+v+1=d)
    (ca : k*u ≤ d) (cb : l*v ≤ d)
    (fa : k=2 → 2*u=d) (fb : l=2 → 2*v=d) :
    (d=3 ∧ k=3 ∧ l=3 ∧ u=1 ∧ v=1) ∨
    (d=4 ∧ k=2 ∧ (l=3 ∨ l=4) ∧ u=2 ∧ v=1) ∨
    (d=6 ∧ k=2 ∧ l=3 ∧ u=3 ∧ v=2) := by
  have ll := Nat.mul_le_mul_left l hv
  have kk := Nat.mul_le_mul_left k hu
  by_cases h : k=2
  · have ku := fa h
    by_cases k2 : l=2
    · have := fb k2
      omega
    by_cases k3 : l=3
    · subst l
      omega
    have := Nat.mul_le_mul_right v (show 4 ≤ l by omega)
    omega
  have ku := Nat.mul_le_mul_right u (show 3 ≤ k by omega)
  have lv := Nat.mul_le_mul_right v (show 3 ≤ l by omega)
  omega

theorem degree_list (d k l u v : Nat)
    (hk : 2 ≤ k) (hkl : k ≤ l) (h0 : u+v+1=d)
    (ca : k*u ≤ d) (cb : l*v ≤ d)
    (fa : k=2 → 0 < u → 2*u=d) (fb : l=2 → 0 < v → 2*v=d) :
    d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=6 := by
  by_cases h : 0 < u ∧ 0 < v
  · have := two_fibers d k l u v h.1 h.2 hk hkl h0 ca cb
      (fun e => fa e h.1) (fun e => fb e h.2)
    omega
  have := Nat.mul_le_mul_right u hk
  have := Nat.mul_le_mul_right v (Nat.le_trans hk hkl)
  omega

/-- If both repeated entries hit a half-sum, exchanging the second endpoint suffices. -/
def quarter (M x : Int) : Prop :=
  4*x = -5*M ∨ 4*x = -3*M ∨ 4*x = -M ∨
    4*x = M ∨ 4*x = 3*M ∨ 4*x = 5*M ∨ 4*x = 7*M

theorem one_choice (M h D B : Int) (hm : M=2*h)
    (hd : 0 < D) (hd' : D < M) (hb : 0 < B) (hb' : B < M)
    (a : D ≠ h) (b : B ≠ h) :
    ¬ quarter M (D+B) ∨ ¬ quarter M (D-B-h) := by
  unfold quarter
  omega

end BoundedAlignment
