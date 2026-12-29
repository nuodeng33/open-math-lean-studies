import EndsSharp
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma

open Finset
noncomputable section
namespace EndCosts
open scoped Classical

variable {α ι : Type} [Fintype α]

def Cost (k : ℕ) : ℕ := if Even k then 3*2^(k-2) else 2^(k-1)

theorem exact_cost (k : ℕ) (hk : 2 ≤ k) : minimal k (Cost k) := by
  unfold Cost
  split
  next he =>
    obtain ⟨n,hn⟩ := he
    have ht : k = 2*(n-1)+2 := by omega
    rw [ht,Nat.add_sub_cancel]
    exact even_exact _
  next he =>
    have hm : k%2 = 1 := by
      by_contra hf
      exact he ⟨k/2,by omega⟩
    have ht : k = 2*(k/2)+1 := by omega
    have h := odd_exact (k/2) (by omega)
    rw [← ht] at h
    rwa [show k - 1 = 2*(k/2) by omega]

def Agrees (J : Finset ι) (x y : Row ι) := ∀ j ∈ J, x j = y j

def Good (v : α → Row ι) (J : Finset ι) : Prop :=
  ∀ f : Row ι → ℤ, (∀ x y, Agrees J x y → f x = f y) →
     ∑ a, f (v a) = ∑ a, f (-v a)

theorem restrict_good {J K : Finset ι} {v : α → Row ι}
    (h : Good v K) (hj : J ⊆ K) : Good v J :=
  fun f hf => h f fun x y he => hf x y (fun i hi => he i (hj hi))

variable {S : Finset ι} {κ : Type}

def pad (p : κ ≃ ↥S) (x : Row κ) : Row ι :=
  fun i => if h : i ∈ S then x (p.symm ⟨i,h⟩) else 0

theorem pad_on (p : κ ≃ ↥S) (x : Row κ) (i : κ) :
    pad p x (p i).val = x i := by
  simp [pad,(p i).property]

theorem pad_neg (p : κ ≃ ↥S) (x : Row κ) : pad p (-x) = -pad p x := by
  funext i
  by_cases h : i ∈ S <;> simp [pad,h]

theorem pad_characterize {v : α → Row κ} (p : κ ≃ ↥S) (h : Hidden v) (J : Finset ι) :
    Good (fun a => pad p (v a)) J ↔ ¬ S ⊆ J := by
  constructor
  · intro hg hs
    apply h.missing
    intro f
    let g : Row ι → ℤ := fun x => f (fun i => x (p i).val)
    have hx : ∀ y, g (pad p y) = f y := by intro y; simp [g,pad_on]
    have hh := hg g (by
      intro x y he
      exact congrArg f (funext fun i => he _ (hs (p i).property)))
    simpa only [hx,← pad_neg] using hh
  · intro hn f hf
    obtain ⟨i,hi,hj⟩ := not_subset.mp hn
    let a := p.symm ⟨i,hi⟩
    have hs := h.each a (fun x => f (pad p x)) (by
      intro x y he
      apply hf
      intro j hJ
      by_cases hS : j ∈ S
      · simp only [pad,dite_eq_left hS]
        apply he
        intro hp
        have hc : j = i := congrArg Subtype.val (p.symm.injective hp)
        exact hj (hc ▸ hJ)
      · simp [pad,hS])
    simpa only [pad_neg] using hs

theorem pad_sum {v : α → Row κ} (p : κ ≃ ↥S) (h : ∀ j, ∑ a, v a j = 0)
    (i : ι) : ∑ a, pad p (v a) i = 0 := by
  by_cases hi : i ∈ S <;> simp [pad,hi,h]

theorem block (S : Finset ι) (hs : 2 ≤ #S) :
    ∃ v : Fin (Cost #S) → Row ι,
      (∀ J, Good v J ↔ ¬ S ⊆ J) ∧ (∀ i, ∑ a, v a i = 0) := by
  obtain ⟨A,I,fA,fI,v,hi,ha,hh,hn⟩ := (exact_cost #S hs).2
  let p : I ≃ ↥S := Fintype.equivOfCardEq (by simpa using hi)
  let e : Fin (Cost #S) ≃ A := Fintype.equivOfCardEq (by simpa using ha.symm)
  refine ⟨fun a => pad p (v (e a)),?_,?_⟩
  · intro J
    rw [← pad_characterize p hh J]
    unfold Good
    refine forall_congr' fun f => ?_
    rw [Equiv.sum_comp e (fun a => f (pad p (v a))),Equiv.sum_comp e (fun a => f (-pad p (v a)))]
  · intro i
    rw [Equiv.sum_comp e (fun a => pad p (v a) i)]
    exact pad_sum p hn i

end EndCosts
end