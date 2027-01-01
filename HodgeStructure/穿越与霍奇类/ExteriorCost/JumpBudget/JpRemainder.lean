import JpFee

noncomputable section

open Finset Classical
namespace Jump

variable {I : Type} {s : Finset I} {w : I → Atom} {p M d : ℕ} {u y : G}

def rest (s : Finset I) (w : I → Atom) (p M : ℕ) (y : G) : Finset I :=
  s \ (K p).biUnion (row s w p M y)

theorem rest_pos (v : Pivot s w p M) (y : G) : 1 ≤ (rest s w p M y).card := by
  obtain ⟨i,hi,dv⟩ := v.large
  apply card_pos.mpr
  refine ⟨i,mem_sdiff.mpr ⟨hi,?_⟩⟩
  intro hm
  obtain ⟨u,_,hj⟩ := mem_biUnion.mp hm
  exact (mem_filter.mp (row_in_fine hj)).2 dv

theorem rest_sum (v : Pivot s w p M) (y : G) {R : Type} [AddCommMonoid R] (f : I → R) :
    (∑ i ∈ rest s w p M y, f i) +
      (∑ u ∈ K p, ∑ i ∈ row s w p M y u, f i) = ∑ i ∈ s, f i := by
  rw [← sum_biUnion (row_disjoint v y)]
  apply sum_sdiff
  intro i hi
  obtain ⟨u,_,hu⟩ := mem_biUnion.mp hi
  exact row_sub _ _ _ _ _ _ hu

theorem rest_length (v : Pivot s w p M) (y : G) :
    (rest s w p M y).card + (row s w p M y 0).card +
    (∑ u ∈ (K p).erase 0, (row s w p M y u).card) = s.card := by
  have h := rest_sum v y (fun _ => (1:ℕ))
  rw [← add_sum_erase (K p) _ (zeroK v.prime.pos)] at h
  simpa [add_assoc] using h

theorem rest_masks (v : Pivot s w p M) (hw : Vanishes s w) (y : G) :
    (∑ i ∈ rest s w p M y, (w i).mask) +
    ∑ i ∈ row s w p M y 0, (Atom.lift p (w i)).mask = 0 := by
  have h := rest_sum v y (fun i => (w i).mask)
  unfold Vanishes at hw
  rw [hw] at h
  refine Eq.trans ?_ h
  apply congrArg (fun x => (∑ i ∈ rest s w p M y, (w i).mask) + x)
  have e := sum_congr (s₂:=K p) rfl (fun u hu => row_mask v hw y hu)
  rw [e,sum_comm (s:=K p)]
  exact sum_congr rfl (fun i hi =>
    Atom.lift_mask v.prime (w i) (mem_filter.mp (row_in_fine hi)).2)

end Jump
