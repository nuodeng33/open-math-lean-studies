module

public import TensorFrontiers.TR10.Cubic.Upper.Check.Terms

/-! Recover all ordered local equations from three triangular tests. -/

@[expose] public section
set_option autoImplicit false
namespace TensorFrontiers.TR10.Cubic.Upper.Check

variable {n m : ℕ} {o i j l : Fin n} {f b : Edges n}

theorem all4_ok (q : Fin 4 → Bool) : all4 q = true ↔ ∀ t, q t = true := by
  simp only [all4,Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩ t
    fin_cases t <;> assumption
  intro h
  exact ⟨⟨⟨h _,h _⟩,h _⟩,h _⟩

theorem edge_same (f : Edges n) (a : Fin 4) (i : Fin n) : edge f a i i = 0 := by
  simp [edge]

theorem edge_flip (f : Edges n) (a : Fin 4) (i j : Fin n) :
    edge f a j i = -edge f a i j := by
  unfold edge
  split_ifs <;> omega

theorem twice_same (b : Edges n) (a : Fin 4) (i : Fin n) : twice b a i i = 0 := by
  simp [twice, edge_same]

theorem twice_flip (b : Edges n) (a : Fin 4) (i j : Fin n) :
    twice b a j i = -twice b a i j := by
  simp only [twice,edge_flip b _ i j]
  split <;> ring

structure Pair (f b : Edges n) (o i j : Fin n) : Prop where
  closed : ∀ a, tag i ≠ some a → tag j ≠ some a →
    edge f a o j - edge f a o i = edge f a i j
  alt : ∀ a, twice b a i j - twice b a o j + twice b a o i =
    mass f o i * edge f a o j - edge f a o i * mass f o j

theorem triangle_ok (h : triangle f b o i j = true) : Pair f b o i j := by
  simp only [triangle,all4_ok,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  constructor
  · intro a hi hj
    exact ((h a).1.resolve_left (not_or.mpr ⟨hi,hj⟩))
  exact fun a => (h a).2

theorem Pair.flip (h : Pair f b o i j) : Pair f b o j i := by
  constructor
  · intro a hj hi
    rw [edge_flip f a i j,← h.closed a hi hj]
    ring
  intro a
  rw [twice_flip b a i j]
  linear_combination -(h.alt a)

theorem Pair.same (f b : Edges n) (o i : Fin n) : Pair f b o i i := by
  constructor
  · intros
    rw [edge_same,sub_self]
  intro a
  rw [twice_same]
  ring

theorem Pair.root (f b : Edges n) (o j : Fin n) : Pair f b o o j := by
  constructor
  · intros
    rw [edge_same,sub_zero]
  intro a
  rw [twice_same,edge_same,show mass f o o = 0 by simp [mass,edge_same]]
  ring

theorem Pair.change_base (hil : Pair f b o l i) (hjl : Pair f b o l j)
    (hij : Pair f b o i j) (a : Fin 4) (hl : tag l = none)
    (hi : tag i ≠ some a) (hj : tag j ≠ some a) :
    edge f a l j - edge f a l i = edge f a i j := by
  have h : tag l ≠ some a := by simp [hl]
  rw [← hil.closed a h hi,← hjl.closed a h hj,← hij.closed a hi hj]
  ring

theorem Pair.mass_sub (h : Pair f b o i j) (hi : tag i = none) (hj : tag j = none) :
    mass f i j = mass f o j - mass f o i := by
  have ha (a : Fin 4) := h.closed a (by simp [hi]) (by simp [hj])
  unfold mass
  rw [← ha 0,← ha 1,← ha 2,← ha 3]
  ring

theorem Pair.change_alt (hil : Pair f b o l i) (hjl : Pair f b o l j)
    (hij : Pair f b o i j) (a : Fin 4)
    (hl : tag l = none) (hi : tag i = none) (hj : tag j = none) :
    twice b a i j - twice b a l j + twice b a l i =
      mass f l i * edge f a i j - edge f a l i * mass f i j := by
  rw [hil.mass_sub hl hi,hij.mass_sub hi hj,
    ← hil.closed a (by simp [hl]) (by simp [hi]),
    ← hij.closed a (by simp [hi]) (by simp [hj])]
  linear_combination hij.alt a - hjl.alt a + hil.alt a

structure Row (T : Fin 4 → Fin n) (f b : Edges n) (near : Near n) : Prop where
  left : tag (T 0) = none
  right : tag (T 1) = none
  order : ordered T = true
  adj : ∀ s, adjacent T near s = true
  coll : ∀ s, collar T f b near s = true
  e12 : Pair f b (T 0) (T 1) (T 2)
  e13 : Pair f b (T 0) (T 1) (T 3)
  e23 : Pair f b (T 0) (T 2) (T 3)

theorem row_ok {F : Faces n m} {near : Near n} {u : Fin m}
    (h : valid F f b near u = true) : Row (F u) f b near := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,all4_ok] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨hl,hr⟩,ho⟩,ha⟩,hc⟩,h₁⟩,h₂⟩,h₃⟩
  exact ⟨(unmarked _).mpr hl,(unmarked _).mpr hr,ho,ha,hc,
    triangle_ok h₁,triangle_ok h₂,triangle_ok h₃⟩

theorem Row.pair {T : Fin 4 → Fin n} {near : Near n} (h : Row T f b near)
    (s t : Fin 4) : Pair f b (T 0) (T s) (T t) := by
  fin_cases s <;> fin_cases t
  · exact Pair.root _ _ _ _
  · exact Pair.root _ _ _ _
  · exact Pair.root _ _ _ _
  · exact Pair.root _ _ _ _
  · exact (Pair.root _ _ _ _).flip
  · exact Pair.same _ _ _ _
  · exact h.e12
  · exact h.e13
  · exact (Pair.root _ _ _ _).flip
  · exact h.e12.flip
  · exact Pair.same _ _ _ _
  · exact h.e23
  · exact (Pair.root _ _ _ _).flip
  · exact h.e13.flip
  · exact h.e23.flip
  exact Pair.same _ _ _ _

end TensorFrontiers.TR10.Cubic.Upper.Check
