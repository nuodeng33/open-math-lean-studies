import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.ByContra

/-! Block counts under the two alternatives from the trace pairing for
a trigonal cover. The geometric origin of the numerical inputs is separate. -/

namespace KSGroups

def admissible (g : ℕ) (x : ℕ × ℕ) : Prop :=
  x.1 ≤ 2*x.2 ∨ 2*g ≤ x.1 + 4*x.2 + 2

theorem residual (g m h b r : ℕ)
    (active : m ≤ 2*b) (fibre : b ≤ h+r)
    (res : r=0 ∨ r+g=m ∨ h+g+3*r ≤ 2*m+1) :
    admissible g (m,h) := by
  simp only [admissible]
  omega

abbrev Board := List (ℕ × ℕ)
def sites (L : Board) : ℕ := (L.map Prod.fst).sum
def variation (L : Board) : ℕ := (L.map Prod.snd).sum
def large (L : Board) : ℕ := (L.filter (fun x => decide (2*x.2 < x.1))).length

theorem estimate (g t : ℕ) (L : Board)
    (h : ∀ x ∈ L, admissible g x)
    (w : ∀ x ∈ L, x.1 ≤ t) :
    (2*g-2) * large L ≤ sites L + 4 * variation L ∧
    sites L ≤ t * large L + 2 * variation L := by
  induction L with
  | nil => simp [sites, variation, large]
  | cons x L ih =>
    have tail := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
      (fun y hy => w y (List.mem_cons_of_mem x hy))
    have wx := w x (List.mem_cons_self ..)
    have hx := h x (List.mem_cons_self ..)
    unfold admissible at hx
    have a : sites (x :: L) = x.1 + sites L := by simp [sites]
    have b : variation (x :: L) = x.2 + variation L := by simp [variation]
    rw [a,b]
    by_cases hv : 2*x.2 < x.1
    · have c : large (x :: L) = large L + 1 := by simp [large, hv]
      rw [c, Nat.mul_add, Nat.mul_add t]
      simp only [Nat.mul_one]
      omega
    · have c : large (x :: L) = large L := by simp [large, hv]
      rw [c]
      omega

theorem forced (g : ℕ) (L : Board)
    (hg : 77 ≤ g) (h : ∀ x ∈ L, admissible g x)
    (d : sites L = 8*g + 58) (v : variation L ≤ 21) :
    ∃ x ∈ L, 2*g+4 ≤ x.1 := by
  by_contra! bad
  have bounds := estimate g (2*g+3) L h (fun x hx => by have := bad x hx; omega)
  have lim : large L ≤ 4 := by
    by_contra hh
    have aux := Nat.mul_le_mul_left (2*g-2) (show 5 ≤ large L by omega)
    omega
  have aux := Nat.mul_le_mul_left (2*g+3) lim
  omega

theorem support_length (g : ℕ) (L : Board)
    (hg : 77 ≤ g)
    (moving : ∀ x ∈ L, ∃ b r : ℕ, x.1 ≤ 2*b ∧ b ≤ x.2 + r ∧
       (r=0 ∨ r+g=x.1 ∨ x.2+g+3*r ≤ 2*x.1+1))
    (d : sites L = 8*g + 58) (v : variation L ≤ 21) :
    ∃ x ∈ L, 2*g+4 ≤ x.1 := by
  apply forced g L hg _ d v
  intro x hx
  obtain ⟨b,r,ht,hf,hr⟩ := moving x hx
  exact residual g x.1 x.2 b r ht hf hr

end KSGroups