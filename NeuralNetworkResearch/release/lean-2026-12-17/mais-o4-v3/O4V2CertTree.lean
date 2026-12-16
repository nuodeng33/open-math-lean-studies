import O4V2CertScore
/-! # From guarded activation tests to an inequality off one small neighborhood -/
namespace MAIS.O4.V2.Cert.Tree
noncomputable section
open MAIS.O4.Dense.Pack

def Near (x y z t : ℝ) : Prop :=
  79*x ≤ 160*y ∧ 160*y ≤ 81*x ∧
  79*x ≤ 160*z ∧ 160*z ≤ 81*x ∧
  x ≤ 80*(y+z-t) ∧ 40*(y+z-t) ≤ x

def Region (i j : Bool) (x y z t : ℝ) : Prop :=
  score i j x y z (relu (0-t)) (relu (y-t)) (relu (z-t)) (relu (y+z-t))
    (relu (x-t)) (relu (x+y-t)) (relu (x+z-t)) (relu (x+y+z-t)) ∨
  (i = true ∧ j = true ∧ Near x y z t)

def Good (i j : Bool) (c : Cone) : Prop :=
  ∀ u : Pt, (∀ k, 0 ≤ u k) → Region i j (c.a.ap u) (c.b.ap u) (c.c.ap u) (c.t.ap u)

def test (i j : Bool) (x y z t : V) : Bool :=
  let e : V := ⟨0,0,0,0⟩
  e.ok t && y.ok t && z.ok t && (y.add z).ok t &&
  x.ok t && (x.add y).ok t && (x.add z).ok t && ((x.add y).add z).ok t &&
  check i j x.tag y.tag z.tag
    (e.sub t).tag (y.sub t).tag (z.sub t).tag ((y.add z).sub t).tag
    (x.sub t).tag ((x.add y).sub t).tag ((x.add z).sub t).tag (((x.add y).add z).sub t).tag

set_option maxHeartbeats 1800000 in
theorem leaf {i j : Bool} {x y z t : V} (h : test i j x y z t) :
    Good i j ⟨x,y,z,t⟩ := by
  intro u hu
  simp only [test,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,he⟩,hf⟩,hg⟩,hh⟩,ht⟩ := h
  have aux {v : V} (h : v.ok t) := V.relu h (hu 0) (hu 1) (hu 2) (hu 3)
  have g := checked (hu 0) (hu 1) (hu 2) (hu 3) (V.repr x) (V.repr y) (V.repr z)
    (aux ha) (aux hb) (aux hc) (aux hd) (aux he) (aux hf) (aux hg) (aux hh) ht
  have hz : V.eval ⟨0,0,0,0⟩ (u 0) (u 1) (u 2) (u 3) = 0 := by simp [V.eval]
  left
  simp only [V.ap_eq]
  simp only [V.eval_add,hz] at g
  exact g

def Fine (c : Cone) : Prop := ∀ k, 79*c.a.nth k ≤ 160*c.b.nth k ∧
    160*c.b.nth k ≤ 81*c.a.nth k ∧ 79*c.a.nth k ≤ 160*c.c.nth k ∧
    160*c.c.nth k ≤ 81*c.a.nth k ∧ c.a.nth k + 80*c.t.nth k ≤ 80*(c.b.nth k+c.c.nth k) ∧
    40*(c.b.nth k+c.c.nth k) ≤ c.a.nth k + 40*c.t.nth k
instance (c : Cone) : Decidable (Fine c) := by unfold Fine; infer_instance

theorem small {c : Cone} (h : Fine c) : Good true true c := by
  intro u hu
  right
  refine ⟨rfl,rfl,?_⟩
  unfold Near V.ap
  simp only [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.mul_sum] 
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> apply Finset.sum_le_sum <;> intro k _
  all_goals
    obtain ⟨h1,h2,h3,h4,h5,h6⟩ := h k
    have a1 : 79*(c.a.nth k : ℝ) ≤ 160*c.b.nth k := by exact_mod_cast h1
    have a2 : 160*(c.b.nth k : ℝ) ≤ 81*c.a.nth k := by exact_mod_cast h2
    have a3 : 79*(c.a.nth k : ℝ) ≤ 160*c.c.nth k := by exact_mod_cast h3
    have a4 : 160*(c.c.nth k : ℝ) ≤ 81*c.a.nth k := by exact_mod_cast h4
    have a5 : (c.a.nth k : ℝ) + 80*c.t.nth k ≤ 80*((c.b.nth k : ℝ)+c.c.nth k) :=
      by exact_mod_cast h5
    have a6 : 40*((c.b.nth k : ℝ)+c.c.nth k) ≤ (c.a.nth k : ℝ) + 40*c.t.nth k :=
      by exact_mod_cast h6
  · linarith only [mul_le_mul_of_nonneg_right a1 (hu k)]
  · linarith only [mul_le_mul_of_nonneg_right a2 (hu k)]
  · linarith only [mul_le_mul_of_nonneg_right a3 (hu k)]
  · linarith only [mul_le_mul_of_nonneg_right a4 (hu k)]
  · linarith only [mul_le_mul_of_nonneg_right a5 (hu k)]
  · linarith only [mul_le_mul_of_nonneg_right a6 (hu k)]

theorem child {p q : Bool} {P Q : Cone} {i j : Fin 4} {k l d : ℕ}
    (hij : i ≠ j) (hl : 0 < l) (h : Next P Q i j k l d) (hq : Good p q Q)
    (u : Pt) (hu : ∀ r, 0 ≤ u r) (hs : k*u j ≤ (l:ℝ)*u i) :
    Region p q (P.a.ap u) (P.b.ap u) (P.c.ap u) (P.t.ap u) := by
  rw [← cut_eq hij hl h.1, ← cut_eq hij hl h.2.1, ← cut_eq hij hl h.2.2.1, ← cut_eq hij hl h.2.2.2]
  exact hq _ (next hl hu hs)

theorem partition {p q : Bool} (i j : Fin 4) (k l d : ℕ) {P Q R : Cone}
    (hq : Good p q Q) (hr : Good p q R)
    (h : i ≠ j ∧ 0 < k ∧ 0 < l ∧ Next P Q j i l k d ∧ Next P R i j k l d) : Good p q P := by
  intro u hu
  rcases le_total ((k:ℝ)*u j) ((l:ℝ)*u i) with e|e
  · exact child h.1 h.2.2.1 h.2.2.2.2 hr u hu e
  · exact child h.1.symm h.2.1 h.2.2.2.1 hq u hu e

#print axioms leaf
#print axioms small
#print axioms partition
end
end MAIS.O4.V2.Cert.Tree

