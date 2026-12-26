module

public import TensorFrontiers.TR10.Binding.Operator

/-! A continuous map taking ordinary CP sums to sums of powers while fixing
the prescribed symmetric tensor. Each slice is computed before any slot
is changed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Matrix Set
open scoped Classical

namespace TensorFrontiers.TR10.Binding

variable {d n r : ℕ}

theorem bind_cp (T : Tensor d n) (i a : Fin d) (p : Probe d n r)
    (hi : p.k ≠ i) (ha : p.k ≠ a) (A B : Factors d n r)
    (hB : ∀ j, B j i = A j i) :
    ∃ C : Factors d n r, bind T i a p (cp A) (cp B) = cp C ∧
      (∀ j, ∃ z : ℂ, ∀ x, C j i x = z * A j a x) ∧
      (∀ j t, t ≠ i → C j t = B j t) := by
  obtain ⟨g, hg⟩ := bind_columns A i a p hi ha
  have hrow : rows B i p.row = rows A i p.row := by
    ext s j
    simp only [rows, side, submatrix_apply, of_apply, id_eq, hB]
  let f : Fin r → Fin n → ℂ := fun j x => (minor i p T).det⁻¹ * g j * A j a x
  let C : Factors d n r := fun j => Function.update (B j) i (f j)
  have hC : ∀ j, C j i = f j := fun j => Function.update_self _ _ _
  have hrest : ∀ j t, t ≠ i → C j t = B j t :=
    fun _ _ ht => Function.update_of_ne ht _ _
  refine ⟨C, ?_, fun j => ⟨(minor i p T).det⁻¹ * g j, fun x => by rw [hC]⟩, hrest⟩
  funext w
  rw [bind, Pi.smul_apply, smul_eq_mul, act_cp, hrow, Finset.mul_sum, cp]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg, ← Finset.mul_prod_erase _ (fun t => C j t (w t)) (mem_univ i), hC]
  have hprod : (∏ t ∈ univ.erase i, C j t (w t)) =
      ∏ t ∈ univ.erase i, B j t (w t) :=
    Finset.prod_congr rfl fun t ht => by rw [hrest j t (mem_erase.mp ht).1]
  rw [hprod]
  simp only [f, mul_assoc]

/-- A subset of slots has been brought to the chosen reference factors.
Proportionality is recorded for each summand separately. -/
def Done (a : Fin d) (s : Finset (Fin d)) (A B : Factors d n r) : Prop :=
  (∀ j i, i ∈ s → ∃ z : ℂ, ∀ x, B j i x = z * A j a x) ∧
    (∀ j i, i ∉ s → B j i = A j i)

theorem bind_subset {T : Tensor d n} (hT : Border T r) (hs : Symmetric T)
    (a : Fin d) (s : Finset (Fin d)) (links : ∀ i ∈ s, Linked T r a i) :
    ∃ U : Tensor d n → Tensor d n, Continuous U ∧ U T = T ∧
      ∀ A : Factors d n r, ∃ B : Factors d n r, U (cp A) = cp B ∧ Done a s A B := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨id, continuous_id, rfl, fun A => ⟨A, rfl, ?_⟩⟩
    simp [Done]
  | @insert i s hi ih =>
    obtain ⟨p, hpa, hpi, hp⟩ := links i (mem_insert_self _ _)
    obtain ⟨U, hU, hUT, hcp⟩ := ih fun t ht => links t (mem_insert_of_mem ht)
    refine ⟨fun S => bind T i a p S (U S), continuous_bind T i a p hU, ?_, ?_⟩
    · dsimp only
      rw [hUT, bind_self hT hs i a p hpi hp]
    intro A
    obtain ⟨B, hUB, hb, hrest⟩ := hcp A
    obtain ⟨C, hC, hci, hct⟩ := bind_cp T i a p hpi hpa A B fun j => hrest j i hi
    refine ⟨C, by dsimp only; rw [hUB, hC], ?_, ?_⟩
    · intro j t ht
      by_cases he : t = i
      · exact he.symm ▸ hci j
      rw [hct j t he]
      exact hb j t ((mem_insert.mp ht).resolve_left he)
    · intro j t ht
      rw [hct j t (fun he => ht (mem_insert.mpr (.inl he)))]
      exact hrest j t fun h => ht (mem_insert_of_mem h)

theorem powers_of_done (a : Fin d) (A B : Factors d n r)
    (h : Done a (univ.erase a) A B) : ∃ P : Powers n r, cp B = powers d P := by
  have hh : ∀ j i, ∃ z : ℂ, ∀ x, B j i x = z * A j a x := by
    intro j i
    by_cases e : i = a
    · subst i
      refine ⟨1, fun x => ?_⟩
      rw [h.2 j a (notMem_erase _ _), one_mul]
    exact h.1 j i (mem_erase.mpr ⟨e, mem_univ _⟩)
  choose g hg using hh
  refine ⟨(fun j => ∏ i, g j i, fun j => A j a), ?_⟩
  funext w
  simp only [cp, powers, hg, Finset.prod_mul_distrib]

/-- A continuous map fixing the specified target that converts arbitrary
CP inputs of length r, including singular inputs, into sums of r powers. -/
theorem converter {T : Tensor d n} (hT : Border T r) (hs : Symmetric T)
    (a : Fin d) (links : ∀ i, i ≠ a → Linked T r a i) :
    ∃ U : Tensor d n → Tensor d n, Continuous U ∧ U T = T ∧
      Set.MapsTo U (Set.range (cp (d := d) (n := n) (r := r)))
        (Set.range (powers d (n := n) (r := r))) := by
  obtain ⟨U, hU, hUT, hcp⟩ :=
    bind_subset hT hs a (univ.erase a) fun i hi => links i (mem_erase.mp hi).1
  refine ⟨U, hU, hUT, ?_⟩
  rintro _ ⟨A, rfl⟩
  obtain ⟨B, hUB, hb⟩ := hcp A
  obtain ⟨P, hP⟩ := powers_of_done a A B hb
  exact ⟨P, hP.symm.trans hUB.symm⟩

theorem symBorder_of_links {T : Tensor d n} (hT : Border T r) (hs : Symmetric T)
    (a : Fin d) (links : ∀ i, i ≠ a → Linked T r a i) :
    SymBorder T r := by
  obtain ⟨U, hU, hUT, hmap⟩ := converter hT hs a links
  have h : SymBorder (U T) r := hmap.closure hU hT
  rwa [hUT] at h

end TensorFrontiers.TR10.Binding
