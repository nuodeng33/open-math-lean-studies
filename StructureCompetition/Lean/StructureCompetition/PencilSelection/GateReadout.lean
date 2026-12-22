module

public import StructureCompetition.PencilSelection.LowBase

/-!
# Absorbing both penultimate readouts into the last factors

PAIR-OBSTRUCTION.md §5. The leading scale is nonzero by the degree of
the output. Two constant shifts remove the two high directions from
the additive correction. Then translate the full low space.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {U W : Reg} {p f g z : ℝ[X]} {c : ℝ}

theorem StandardPair.constants (hs : StandardPair f g) (a b : ℝ) :
    StandardPair (f+C a) (g+C b) := by
  have h₁ : (C a).natDegree < f.natDegree := by rw [natDegree_C,hs.deg1];decide
  have h₂ : (C b).natDegree < g.natDegree := by rw [natDegree_C,hs.deg2];decide
  exact ⟨hs.first.add_of_left (degree_lt_degree h₁),
    (natDegree_add_eq_left_of_natDegree_lt h₁).trans hs.deg1,
    hs.second.add_of_left (degree_lt_degree h₂),
    (natDegree_add_eq_left_of_natDegree_lt h₂).trans hs.deg2⟩

theorem LowBase.output (h : LowBase U W) (hf : f ∈ W) (hg : g ∈ W)
    (hs : StandardPair f g) (hz : z ∈ U) (hc : c ≠ 0) :
    OrdinaryOutput (C c*(f*g)+z) := by
  let t := centerShift f
  have ht := h.translate t
  obtain ⟨ho,he⟩ := ht.ordinary (Submodule.mem_map_of_mem hf)
    (Submodule.mem_map_of_mem hg) (hs.translate t) hs.centered
  refine ⟨_,_,taylor t z,c,-t,hs.translate t,hs.centered,ho,?_,hc,?_⟩
  · rw [he];exact Submodule.mem_map_of_mem hz
  rw [map_add,taylor_mul,taylor_C,taylor_mul,taylor_taylor,taylor_taylor,
    taylor_taylor,neg_add_cancel,taylor_zero,taylor_zero,taylor_zero]

theorem LowBase.readout (h : LowBase U W) (hf : f ∈ W) (hg : g ∈ W)
    (hs : StandardPair f g) (hp : p ∈ augment W (f*g)) (hd : p.natDegree = 44) :
    OrdinaryOutput p := by
  have he := h.change hf hg hs
  have h₁ : (1:ℝ[X]) ∈ U := program_contains h.program initial_one
  have h₂ : U ≤ W := by rw [he];exact le_sup_left.trans le_sup_left
  obtain ⟨v,hv,c,rfl⟩ := mem_augment.mp hp
  have hc : c ≠ 0 := by
    intro hz
    rw [hz,zero_smul,add_zero] at hd
    have hw : bounded W 24 := by
      rw [he]
      exact bounded_augment (bounded_augment (bounded_mono h.cap (by decide)) hs.deg1.le)
        (hs.deg2.trans_le (by decide))
    have := hw _ hv
    omega
  rw [he] at hv
  obtain ⟨a,b,u,hu,rfl⟩ := pair_decompose hv
  obtain ⟨A,rfl⟩ : ∃ x : ℝ, a = c*x := ⟨a/c,(mul_div_cancel₀ a hc).symm⟩
  obtain ⟨B,rfl⟩ : ∃ x : ℝ, b = c*x := ⟨b/c,(mul_div_cancel₀ b hc).symm⟩
  have hm := h.output (W.add_mem hf (h₂ (constant_in h₁ B)))
    (W.add_mem hg (h₂ (constant_in h₁ A))) (hs.constants B A)
    (U.sub_mem hu (constant_in h₁ (c*A*B))) hc
  convert hm using 1
  simp only [smul_eq_C_mul,map_mul]
  ring

end
end StructureCompetition.PencilSelection
