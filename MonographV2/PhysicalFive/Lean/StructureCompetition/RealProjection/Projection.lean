module

public import StructureCompetition.RealProjection.Layers

/-! Projection of a finite family of one-variable sign tests over arbitrary coefficient rings. -/
@[expose] public section
namespace StructureCompetition.RealProjection
open Polynomial Set Filter Topology
open scoped Polynomial
noncomputable section

open scoped Classical

variable {R : Type*} [CommRing R]
variable {S : Finset R[X]} {p : R[X]} {d : ℕ}

theorem base_case (h : Below S 0) : Projects S := by
  refine ⟨S.image (fun p => p.coeff 0),?_⟩
  intro x y hh a
  refine ⟨a,?_⟩
  intro q hq
  have hz := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h q hq))
  rw [value,value,hz,Polynomial.map_C,Polynomial.map_C,eval_C,eval_C]
  exact hh _ (Finset.mem_image.mpr ⟨q,hq,rfl⟩)

lemma drop (h : Below S p.natDegree) (hs : p ∈ S) (hp : 0 < p.natDegree) :
    (layer (pad (smaller p (S.erase p))) p.natDegree).card < (layer S p.natDegree).card := by
  have hb : Below (S.erase p) p.natDegree := fun q hq => h q (Finset.mem_erase.mp hq).2
  have ht := (pad_layer (below_smaller hb hp) hp).trans (layer_smaller hb hp)
  apply Finset.card_lt_card
  refine ⟨ht.trans (Finset.filter_subset_filter _ (Finset.erase_subset _ _)),fun c => ?_⟩
  have hx := ht (c (Finset.mem_filter.mpr ⟨hs,rfl⟩))
  exact Finset.notMem_erase _ _ (Finset.mem_filter.mp hx).1

theorem project_below (hf : Full S) (hb : Below S d) : Projects S := by
  induction d generalizing S with
  | zero => exact base_case hb
  | succ d prev =>
    induction n : (layer S (d+1)).card using Nat.strong_induction_on generalizing S with
    | ind k ih =>
      by_cases ht : ∃ p ∈ S, p.natDegree = d+1
      · obtain ⟨p,hp,hd⟩ := ht
        have high : Below S p.natDegree := hd.symm ▸ hb
        have pos : 0 < p.natDegree := hd.symm ▸ Nat.succ_pos _
        have hq : Below (S.erase p) p.natDegree :=
          fun q hq => high _ (Finset.mem_erase.mp hq).2
        have he := (below_smaller hq pos).pad
        have hk := drop high hp pos
        rw [hd] at he hk
        have hs := ih _ (hk.trans_eq n) (pad_full _) he rfl
        have hf' := full_erase hf high pos
        have hn : derivative p ≠ p := fun eq => (natDegree_derivative_lt pos.ne').ne
          (congrArg natDegree eq)
        have h' := extend_one pos hf' (Finset.mem_erase.mpr ⟨hn,hf p hp⟩)
          (hs.mono (subset_pad _))
        rwa [Finset.insert_erase hp] at h'
      apply prev hf
      intro p hp
      have h := hb p hp
      have h' : p.natDegree ≠ d+1 := fun e => ht ⟨p,hp,e⟩
      omega

theorem project (S : Finset R[X]) : Projects S := by
  have h : Below S (S.sup natDegree) := fun q hq => Finset.le_sup hq
  exact (project_below (pad_full S) h.pad).mono (subset_pad _)

end

end StructureCompetition.RealProjection
