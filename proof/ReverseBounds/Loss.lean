module

public import ReverseBounds.Stable

@[expose] public section

namespace MultiplicationBudget.ReverseBounds
open Polynomial
noncomputable section

open BudgetAsymptotics.Circuit

/-- Two lists of coefficients retained at a gate. -/
def firstRows (D : Finset ℕ) (a : ℕ) := D.filter (fun j => j ≤ a)
def freeRows (D : Finset ℕ) (a z : ℕ) :=
  (firstRows D a).filter (fun j => a+j ≤ z ∨ a+j ∈ D)

/-- The higher rows are omitted twice. An old higher pivot can spare
the corresponding lower row from this accounting. -/
def highRows (D : Finset ℕ) (a : ℕ) := D.filter (fun j => a < j)
def charged (D : Finset ℕ) (a z : ℕ) :=
  (firstRows D a).filter (fun j => z < a+j ∧ a+j ∉ D)
def cost (D : Finset ℕ) (a z : ℕ) := 2*(highRows D a).card + (charged D a z).card

theorem first_high (D : Finset ℕ) (a : ℕ) :
    (firstRows D a).card + (highRows D a).card = D.card := by
  simpa only [firstRows,highRows,not_le] using
    (Finset.card_filter_add_card_filter_not (s := D) (fun j => j ≤ a))

theorem free_charged (D : Finset ℕ) (a z : ℕ) :
    (freeRows D a z).card + (charged D a z).card = (firstRows D a).card := by
  simpa only [freeRows,charged,not_or,not_le] using
    (Finset.card_filter_add_card_filter_not (s := firstRows D a) (fun j => a+j ≤ z ∨ a+j ∈ D))

theorem cost_balance (D : Finset ℕ) (a z : ℕ) :
    (firstRows D a).card + (freeRows D a z).card + cost D a z = 2*D.card := by
  unfold cost
  have := first_high D a
  have := free_charged D a z
  omega

variable {K : Type} [Field K] [CharZero K] {s : Finset K} {D : Finset ℕ}
  {p q : K[X]} {V : Space K}

theorem Defined.pay (h : Defined (generated s) V) (piv : Pivots V D)
    (hp : p ∈ V) (hq : q ∈ V) (deg : q.natDegree ≤ p.natDegree) (outside : p*q ∉ V) :
    ∃ (z : ℕ) (t : Finset K), z ∉ D ∧ z ≤ (p*q).natDegree ∧
      t.card + cost D p.natDegree z ≤ s.card + 2*D.card ∧
      Defined (generated t) (adjoin V (p*q)) ∧ Pivots (adjoin V (p*q)) (insert z D) := by
  classical
  obtain ⟨v,hv,hz,zle,next⟩ := piv.reduce outside
  let z := (p*q-v).natDegree
  let A := (firstRows D p.natDegree).image p.coeff
  let B := (freeRows D p.natDegree z).image q.coeff
  let t := s ∪ (A ∪ B)
  have ht : Defined (generated t) V := h.mono (generated_mono Finset.subset_union_left)
  have hx : Over (generated t) p := by
    apply ht.known piv hp
    intro j hj le
    exact in_generated (Finset.mem_union_right _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨hj,le⟩,rfl⟩)))
  have pn : p ≠ 0 := fun eq => outside (by rw [eq,zero_mul];exact V.zero_mem)
  have hy : Over (generated t) q := by
    apply ht.partner piv hq deg hx pn hv (z := z) le_rfl
    intro j hj le cond
    exact in_generated (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hj,le⟩,cond⟩,rfl⟩)))
  refine ⟨z,t,hz,zle,?_,ht.extend (hx.mul hy),next⟩
  have hA : A.card ≤ (firstRows D p.natDegree).card := Finset.card_image_le
  have hB : B.card ≤ (freeRows D p.natDegree z).card := Finset.card_image_le
  have hc : t.card ≤ s.card + (A.card+B.card) :=
    (Finset.card_union_le ..).trans (Nat.add_le_add_left (Finset.card_union_le ..) _)
  have := cost_balance D p.natDegree z
  omega

end
end MultiplicationBudget.ReverseBounds
