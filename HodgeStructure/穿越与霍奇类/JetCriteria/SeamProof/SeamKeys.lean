import SeamDrop

namespace Seam

theorem roll (z : ℕ) (xs ys : List ℕ) :
    (z :: (xs ++ ys)).Perm (xs ++ z :: ys) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (List.Perm.swap x z (xs ++ ys)).trans (List.Perm.cons x ih)

def Large (S : ℕ → ℕ → Prop) : Prop :=
  ∀ t : ℕ, ∃ d m, S d m ∧ t ≤ d ∧ t ≤ m

/-- Degrees and dimensions in S are unscaled. The common auxiliary component
and the two hyperplane splits come from the ordered replacement construction.
Input is data at each step, not the endpoint orientation. -/
def Bridges (l : Ledger) (S : ℕ → ℕ → Prop) : Prop :=
  ∀ n r i : ℕ, 0 < n → 2 ≤ r → 0 < i → Prior l n →
    S (2*n+2*r-2) (2*i+2) →
    Nonempty (Route r (l n (List.replicate r (2*i)) false))

variable {l : Ledger} {S : ℕ → ℕ → Prop}
variable (h : Split l) {n : ℕ} (hn : 0 < n) (hp : Prior l n)
include h hn hp

theorem extract (hS : Large S) (ev : ∀ d m, S d m → d % 2 = 0 ∧ m % 2 = 0)
    (b : Bridges l S) (s w : ℕ) :
    ∃ i : ℕ, w ≤ 2*i ∧ l n (List.replicate s (2*i)) false := by
  obtain ⟨d,m,H,hd,hm⟩ := hS (2*n+2*s+w+4)
  obtain ⟨ed,em⟩ := ev d m H
  let r := d/2+1-n
  let i := m/2-1
  have eqD : d = 2*n+2*r-2 := by unfold r; omega
  have eqM : m = 2*i+2 := by unfold i; omega
  have h₁ : s ≤ r := by unfold r; omega
  have h₂ : 2 ≤ r := by unfold r; omega
  have h₃ : 0 < i := by unfold i; omega
  have h₄ : w ≤ 2*i := by unfold i; omega
  rw [eqD,eqM] at H
  obtain ⟨e⟩ := b n r i hn h₂ h₃ hp H
  exact ⟨i,h₄,reduce_count h hn hp r i (reach e) s h₁⟩

theorem shape (r : ℕ) (old : ∀ ys : List ℕ, ys.length < r → l n ys false)
    (u : ℕ) (xs ys : List ℕ) (len : xs.length + ys.length = r)
    (bound : ∀ i ∈ xs, i ≤ u)
    (a : l n (List.replicate xs.length u ++ ys) false) :
    l n (xs ++ ys) false := by
  induction xs generalizing ys with
  | nil => exact a
  | cons x xs ih =>
    rw [List.length_cons, List.replicate_succ, List.cons_append] at a
    rw [List.length_cons] at len
    have a' := h.reorder n _ _ (roll u (List.replicate xs.length u) ys) a
    have c := ih (u::ys) (by rw [List.length_cons]; omega)
      (fun i hi => bound i (List.mem_cons_of_mem x hi)) a'
    have d := h.reorder n _ _ (roll u xs ys).symm c
    exact drop_front h hn hp (xs ++ ys)
      (old _ (by rw [List.length_append]; omega))
      u x (bound x (List.mem_cons_self)) d

end Seam
