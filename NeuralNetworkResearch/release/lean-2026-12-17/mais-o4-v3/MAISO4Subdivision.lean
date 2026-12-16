import MAISO4Cone
/-! # Checked simplicial subdivisions
A split is certified by one two-ray equality per row and an identity on
the other rays. The scaling of the common ray can be arbitrary positive. -/
open scoped BigOperators Classical
namespace MAIS.O4.Dense
noncomputable section
variable {a b c t x y r p w z D : ℝ}

namespace Pack
abbrev Pt := Fin 4 → ℝ

def V.nth (v : V) (i : Fin 4) := if i = 0 then v.a else if i = 1 then v.b else
    if i = 2 then v.c else v.d

def V.ap (v : V) (u : Pt) := ∑ r, (v.nth r:ℝ)*u r
theorem V.ap_eq (v : V) (u : Pt) : v.ap u = v.eval (u 0) (u 1) (u 2) (u 3) := by
  simp [ap,nth,eval,Fin.sum_univ_succ]
  ring

def Cut (p q : V) (i j : Fin 4) (k l d : ℕ) : Prop :=
  k*p.nth i+l*p.nth j = d*q.nth j ∧ ∀ r, r ≠ j → p.nth r = q.nth r

instance (p q : V) (i j : Fin 4) (k l d : ℕ) : Decidable (Cut p q i j k l d) := by
  unfold Cut; infer_instance

def step (u : Pt) (i j : Fin 4) (k l d : ℕ) : Pt :=
  fun r => if r = i then u i - k*(u j/l) else if r = j then d*(u j/l) else u r

theorem next {u : Pt} {i j : Fin 4} {k l d : ℕ} (hl : 0 < l) (hu : ∀ r, 0 ≤ u r)
    (h : k*u j ≤ (l:ℝ)*u i) : ∀ r, 0 ≤ step u i j k l d r := by
  intro r
  unfold step
  split
  · refine sub_nonneg.mpr ?_
    rw [←mul_div_assoc]
    exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm (u i)])
  · split
    · exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (hu j) (Nat.cast_nonneg _))
    · exact hu r

theorem cut_eq {p q : V} {i j : Fin 4} {k l d : ℕ} (hij : i ≠ j) (hl : 0 < l)
    (h : Cut p q i j k l d) (u : Pt) : q.ap (step u i j k l d) = p.ap u := by
  have hq : (k:ℝ)*p.nth i+(l:ℝ)*p.nth j = (d:ℝ)*q.nth j := by exact_mod_cast h.1
  let e := p.nth i * (k:ℝ)*(u j/l)
  have he (r : Fin 4) : (q.nth r:ℝ)*step u i j k l d r =
      p.nth r*u r + (if r=j then e else 0) - (if r=i then e else 0) := by
    by_cases hi : r=i
    · subst r
      simp only [step,ite_true,if_neg hij,← h.2 _ hij,e]
      ring
    by_cases hj : r=j
    · subst r
      simp only [step,ite_true,if_neg hi,e]
      field_simp
      linear_combination -(u j)*hq
    simp [step,hi,hj,h.2 _ hj]
  unfold V.ap
  simp_rw [he]
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib]
  simp

def Next (P Q : Cone) (i j : Fin 4) (k l d : ℕ) : Prop :=
  Cut P.a Q.a i j k l d ∧ Cut P.b Q.b i j k l d ∧
  Cut P.c Q.c i j k l d ∧ Cut P.t Q.t i j k l d

instance (P Q : Cone) (i j : Fin 4) (k l d : ℕ) : Decidable (Next P Q i j k l d) := by
  unfold Next; infer_instance

theorem part {P Q : Cone} {i j : Fin 4} {k l d : ℕ} (hij : i ≠ j) (hl : 0 < l)
    (h : Next P Q i j k l d) (hq : Q.Positive) (u : Pt) (hu : ∀ r, 0 ≤ u r)
    (hs : k*u j ≤ (l:ℝ)*u i) :
    0 ≤ F (P.a.ap u) (P.b.ap u) (P.c.ap u) (P.t.ap u) := by
  rw [←cut_eq hij hl h.1,←cut_eq hij hl h.2.1,←cut_eq hij hl h.2.2.1,←cut_eq hij hl h.2.2.2]
  simp only [V.ap_eq]
  have hn := next (d:=d) hl hu hs
  exact hq _ _ _ _ (hn 0) (hn 1) (hn 2) (hn 3)

theorem splitC (i j : Fin 4) (k l d : ℕ) {P Q R : Cone} (hq : Q.Positive) (hr : R.Positive)
    (h : i ≠ j ∧ 0 < k ∧ 0 < l ∧ Next P Q i j k l d ∧ Next P R j i l k d) : P.Positive := by
  intro x y z w hx hy hz hw
  let u : Pt := ![x,y,z,w]
  have hu : ∀ r, 0 ≤ u r := by intro r; fin_cases r <;> simp [u,hx,hy,hz,hw]
  have he : 0 ≤ F (P.a.ap u) (P.b.ap u) (P.c.ap u) (P.t.ap u) := by
    rcases le_total ((k:ℝ)*u j) ((l:ℝ)*u i) with he|he
    · exact part h.1 h.2.2.1 h.2.2.2.1 hq u hu he
    · exact part h.1.symm h.2.1 h.2.2.2.2 hr u hu he
  simp only [V.ap_eq] at he
  exact he

#print axioms splitC
end Pack

end
end MAIS.O4.Dense
