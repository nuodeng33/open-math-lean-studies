import JpCircle

noncomputable section

open Finset Classical
namespace Jump

abbrev E := G → ℤ

def unitAt (a : G) : E := fun t => if t = a then 1 else 0

def dist (p : ℕ) (a : G) : E :=
  unitAt (p • a) - ∑ u ∈ K p, unitAt (a + u)

inductive Fill (d cap : ℕ) : ℕ → E → Prop
  | zero : Fill d cap 0 0
  | atom {p : ℕ} {a : G} (hp : p.Prime) (dv : p ∣ d) (limit : p < cap) (base : d • a = 0) :
      Fill d cap (p-1) (dist p a)
  | plus {a b : ℕ} {u v : E} (h : Fill d cap a u) (k : Fill d cap b v) :
      Fill d cap (a+b) (u+v)
  | neg {a : ℕ} {u : E} (h : Fill d cap a u) : Fill d cap a (-u)
  | inc {a b : ℕ} {u : E} (h : Fill d cap a u) (h' : a ≤ b) : Fill d cap b u

theorem fill_sum {I : Type} {d cap : ℕ} (s : Finset I)
    (f : I → ℕ) (V : I → E) (h : ∀ i ∈ s, Fill d cap (f i) (V i)) :
    Fill d cap (∑ i ∈ s, f i) (∑ i ∈ s, V i) := by
  induction s using Finset.induction_on with
  | empty => simpa using Fill.zero (d:=d) (cap:=cap)
  | @insert a s ha ih =>
    rw [sum_insert ha,sum_insert ha]
    exact (h a (by simp)).plus (ih fun i hi => h i (mem_insert_of_mem hi))

structure Atom where
  n : ℕ
  x : G
  sign : ℤ

namespace Atom

def regular (d : ℕ) (a : Atom) : Prop :=
  0 < a.n ∧ d • a.x = 0 ∧ (a.sign = 1 ∨ a.sign = -1)

def mask (a : Atom) : E := fun t => if a.n • t = a.x then a.sign else 0

def cash (a : Atom) : E := a.sign • unitAt a.x

def shift (a : Atom) (u : G) : Atom := {a with x := a.x + a.n • u}

def flip (a : Atom) : Atom := {a with sign := -a.sign}

def lift (p : ℕ) (a : Atom) : Atom := {a with n := p*a.n, x := p • a.x}

theorem shift_mask (a : Atom) (u t : G) : (a.shift u).mask t = a.mask (t-u) := by
  by_cases eq : a.n • t = a.x + a.n • u <;> simp [shift, mask, smul_sub,sub_eq_iff_eq_add,eq]

theorem flip_mask (a : Atom) : a.flip.mask = -a.mask := by
  ext t
  by_cases eq : a.n • t = a.x <;> simp [flip,mask,eq]

theorem flip_cash (a : Atom) : a.flip.cash = -a.cash := by simp [flip,cash]

theorem translate {p : ℕ} (pp : p.Prime) (a : Atom) (h : ¬ p ∣ a.n)
    (f : G → E) : (∑ u ∈ K p, f (a.x + a.n • u)) =
        ∑ u ∈ K p, f (a.x + u) := by
  conv_rhs => rw [← permK pp h]
  rw [sum_image]
  intro x hx y hy he
  change a.n • x = a.n • y at he
  exact sub_eq_zero.mp (injectK pp h (subK pp.pos hx hy)
    (by rw [smul_sub,he,sub_self]))

theorem lift_mask {p : ℕ} (pp : p.Prime) (a : Atom) (h : ¬ p ∣ a.n) :
    (lift p a).mask = ∑ u ∈ K p, (a.shift u).mask := by
  let f (x : G) := ({a with x := x} : Atom).mask
  change _ = ∑ u ∈ K p, f (a.x + a.n • u)
  rw [translate pp a h f]
  ext t
  simp only [Finset.sum_apply]
  simp only [mask, lift, mul_smul, f]
  simp_rw [add_comm a.x, ← sub_eq_iff_eq_add]
  rw [sum_ite_eq]
  simp only [memK pp.pos, smul_sub,sub_eq_zero]

theorem lift_paid {p d cap : ℕ} (pp : p.Prime) (div : p ∣ d) (limit : p < cap)
    (a : Atom) (h : ¬ p ∣ a.n) (reg : regular d a) :
    Fill d cap (p-1) ((lift p a).cash - ∑ u ∈ K p, (a.shift u).cash) := by
  have b := Fill.atom pp div limit reg.2.1
  rcases reg.2.2 with e|e
  · simpa [cash,lift,shift,e,translate pp a h unitAt,dist] using b
  · simpa [cash,lift,shift,e,sum_neg_distrib,translate pp a h unitAt,dist,sub_eq_add_neg,add_comm] using b.neg

end Atom
end Jump
