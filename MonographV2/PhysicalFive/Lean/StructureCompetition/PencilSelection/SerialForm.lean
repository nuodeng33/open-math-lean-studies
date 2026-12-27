module

public import StructureCompetition.PencilSelection.RecoveredClosure

/-!
# Serial pairs use a freely shifted twenty before the final product

PAIR-OBSTRUCTION.md §§2–3. Keep the whole prefix in the shift.
The quartic also retains its full lower part. These two freedoms
are needed in the mixed 16,20,24 history.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg} {f g p q : ℝ[X]}

theorem replace_column {n : ℕ} (hv : bounded V n) (hp : p ∈ augment V q)
    (hd : n < p.natDegree) : augment V q = augment V p := by
  obtain ⟨a,ha,c,he⟩ := mem_augment.mp hp
  have hc : c ≠ 0 := by
    intro h
    rw [h,zero_smul,add_zero] at he
    exact (above_bound hv hd) (he ▸ ha)
  have hq : C c*q ∈ augment V p := by
    rw [← smul_eq_C_mul,eq_sub_of_add_eq' he]
    exact (augment V p).sub_mem (new_mem _ _) (old_mem ha)
  exact le_antisymm (augment_le le_sup_left (remove_scalar_mem hc hq))
    (augment_le le_sup_left hp)

theorem serial_factor {A : SixPair V} (hs : A.serial) :
    ∃ p ∈ augment V A.fifth, ∃ q ∈ A.prefixData.second,
      p.natDegree = 20 ∧ q.natDegree = 4 ∧ A.sixth = p*q := by
  rcases hs.2.2.2 with h|h
  · exact ⟨_,A.c,_,h.2.2,h.1,h.2.1,rfl⟩
  exact ⟨_,A.d,_,h.2.2,h.1,h.2.1,mul_comm _ _⟩

theorem SixPair.fifth_swap {A : SixPair V} (hs : A.serial) (hg : g ∈ A.output)
    (hd : g.natDegree = 20) : augment V A.fifth = augment V g := by
  have hb := bounded_augment (bounded_mono A.prefixData.bound (by decide : 16 ≤ 20)) hs.1.le
  have hv : g ∈ augment V A.fifth :=
    (high_augment hb (show 20 < A.sixth.natDegree by rw [hs.2.1];decide) hg).resolve_right
      (by rw [hd,hs.2.1]; decide)
  exact replace_column A.prefixData.bound hv (by omega)

theorem serial_expansion {U : Reg} (hb : bounded V 16)
    (hp : p ∈ augment V g) (hq : q ∈ U) (h₁ : (1:ℝ[X]) ∈ U)
    (hd : p.natDegree = 20) (hf : f ∈ augment (augment V g) (p*q)) :
    ∃ D ∈ U, ∃ u ∈ V, ∃ v ∈ V, f = (g+u)*D+v := by
  obtain ⟨z,hz,t,rfl⟩ := mem_augment.mp hf
  obtain ⟨v,hv,b,rfl⟩ := mem_augment.mp hz
  obtain ⟨a,ha,c,he⟩ := mem_augment.mp hp
  have hc : c ≠ 0 := by
    intro h
    rw [h,zero_smul,add_zero] at he
    exact above_bound hb (show 16 < p.natDegree by omega) (he ▸ ha)
  let u := C c⁻¹*a
  have hu : u ∈ V := mul_C_mem _ ha
  have heq : p = C c*(g+u) := by
    rw [← he,smul_eq_C_mul,mul_add,show u=C c⁻¹*a from rfl,← mul_assoc,
      ← map_mul,mul_inv_cancel₀ hc,map_one,one_mul,add_comm]
  have hc' : C b ∈ U := by simpa using mul_C_mem b h₁
  refine ⟨_,U.add_mem hc' (mul_C_mem (t*c) hq),u,hu,_,V.sub_mem hv (mul_C_mem b hu),?_⟩
  rw [heq,smul_eq_C_mul,smul_eq_C_mul,map_mul]
  ring

theorem SixPair.serial_form {A : SixPair V} (hs : A.serial)
    (hf : f ∈ A.output) (hg : g ∈ A.output) (hd : g.natDegree = 20) :
    ∃ D ∈ A.prefixData.second, ∃ u ∈ V, ∃ v ∈ V, f = (g+u)*D+v := by
  obtain ⟨p,hp,q,hq,he,_,ht⟩ := serial_factor hs
  have h₁ := A.prefixData.L.include (program_contains A.prefixData.start initial_one)
  have hb := A.fifth_swap hs hg hd
  rw [hb] at hp
  apply serial_expansion A.prefixData.bound hp hq h₁ he
  change f ∈ augment (augment V A.fifth) A.sixth at hf
  rwa [ht,hb] at hf

end
end StructureCompetition.PencilSelection
