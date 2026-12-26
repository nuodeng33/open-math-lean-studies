module

public import RankCompetition.NR01.TransferScaleKernel

/-! A sum of two outer products separates over the same field
if one factor has a private row and column, or if there are
two private rows and the column profiles are independent. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real
open scoped Classical

namespace RankCompetition.NR01.Transfer.Scale
open OddPower

variable {n k : ℕ}

def Private (u a : Fin n → ℝ) := ∃ i, u i ≠ 0 ∧ a i = 0

def Different (u a : Fin n → ℝ) := ∃ i j, u i * a j ≠ u j * a i

def Core (n k : ℕ) (u v : Fin n → ℝ) := ∀ i j, Defined n k (u i*v j)

structure Two (n k : ℕ) (u v a b : Fin n → ℝ) : Prop where
  pos : 0 < n
  prime : Nat.Coprime k n
  total : ∀ i j, Defined n k (u i*v j + a i*b j)

variable {u v a b : Fin n → ℝ}

lemma Two.swap (h : Two n k u v a b) : Two n k a b u v :=
  ⟨h.pos,h.prime,fun i j => by rw [add_comm];exact h.total _ _⟩

lemma Two.flip (h : Two n k u v a b) : Two n k v u b a :=
  ⟨h.pos,h.prime,fun i j => by rw [mul_comm,mul_comm (b i)];exact h.total _ _⟩

lemma Core.flip (h : Core n k u v) : Core n k v u := fun i j => by rw [mul_comm];exact h _ _

lemma Two.other (h : Two n k u v a b) (hu : Core n k u v) : Core n k a b := by
  intro i j
  simpa only [add_sub_cancel_left] using (h.total i j).sub (hu i j)

lemma Two.corner (h : Two n k u v a b) (hu : Private u a) (hv : Private v b) :
    Core n k u v := by
  obtain ⟨i,hi,ha⟩ := hu
  obtain ⟨j,hj,hb⟩ := hv
  have hx (x) : Defined n k (u x*v j) := by simpa only [hb,mul_zero,add_zero] using h.total x j
  have hy (y) : Defined n k (u i*v y) := by simpa only [ha,zero_mul,add_zero] using h.total i y
  intro x y
  apply Defined.cancel h.pos h.prime _ (hx i) (mul_ne_zero hi hj)
  rw [show u x*v y*(u i*v j)=u x*v j*(u i*v y) by ring]
  exact (hx x).mul (hy y)

lemma Two.rows (h : Two n k u v a b) (hu : Private u a)
    (ha : Private a u) (hd : Different v b) : Core n k u v := by
  obtain ⟨i,hi,hi'⟩ := hu
  obtain ⟨t,ht,ht'⟩ := ha
  obtain ⟨j,l,hne⟩ := hd
  have hf (y) : Defined n k (u i*v y) := by simpa only [hi',zero_mul,add_zero] using h.total i y
  have hg (y) : Defined n k (a t*b y) := by simpa only [ht',zero_mul,zero_add] using h.total t y
  let D := u i*v j*(a t*b l) - u i*v l*(a t*b j)
  have hD : D ≠ 0 := by
    rw [show D = u i*a t*(v j*b l-v l*b j) by unfold D;ring]
    exact mul_ne_zero (mul_ne_zero hi ht) (sub_ne_zero.mpr hne)
  have hs : Defined n k D := ((hf j).mul (hg l)).sub ((hf l).mul (hg j))
  intro x y
  apply Defined.cancel h.pos h.prime _ hs hD
  rw [show u x*v y*D = u i*v y*((u x*v j+a x*b j)*(a t*b l) -
    (u x*v l+a x*b l)*(a t*b j)) by unfold D;ring]
  exact (hf y).mul (((h.total x j).mul (hg l)).sub ((h.total x l).mul (hg j)))

lemma Two.both (h : Two n k u v a b)
    (hs : Private u a ∨ Private b v) (ht : Private a u ∨ Private v b)
    (hd : Different u a) (he : Different v b) : Core n k u v ∧ Core n k a b := by
  suffices hh : Core n k u v from ⟨hh,h.other hh⟩
  rcases hs with hs|hs <;> rcases ht with ht|ht
  · exact h.rows hs ht he
  · exact h.corner hs ht
  · exact h.swap.other (h.swap.corner ht hs)
  exact (h.flip.rows ht hs hd).flip

end RankCompetition.NR01.Transfer.Scale
