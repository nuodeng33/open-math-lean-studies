module

public import StructureCompetition.PencilSelection.ProductPosition

/-!
# Every ordinary pair gives two marks or one mark and the twenty

PAIR-OBSTRUCTION.md §5. The nonzero two-row minor of the actual
last gates forbids two copies of the lower direction, as well as
two coincident finite positions. This argument respects either
order of the two genuine multiplications.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def ChartPair (P : Prefix) (F G : ℝ[X]) :=
  separated P F G 0 ∨ ((∃ s, mark P F G s) ∧ LowMark P G)

variable {P : Prefix} {F G p q : ℝ[X]} {V : Reg}

theorem high_separated (hp : HighMark P F G p) (hq : HighMark P F G q)
    (hn : headMinor p q ≠ 0) : separated P F G 0 := by
  obtain ⟨s,hs,he⟩ := hp
  obtain ⟨t,ht,hf⟩ := hq
  have hst : s ≠ t := by
    intro heq
    apply hn
    rw [headMinor,he,hf,heq]
    ring
  exact ⟨s,t,hst,abs_pos.mpr (sub_ne_zero.mpr hst),hs,ht⟩

theorem SixPair.chart {A : SixPair V} (hd : A.direct) (hf : F ∈ A.output)
    (hg : G ∈ A.output) (hs : StandardPair F G) (hv : P.V = V) : ChartPair P F G := by
  have he : A.output = P.plane F G := by
    have hm : headMinor G F ≠ 0 := by
      rw [show headMinor G F = -headMinor F G by unfold headMinor;ring,hs.minor]
      norm_num
    unfold Prefix.plane
    rw [hv]
    exact (pair_change A.prefixData.bound hg hf hm).2
  have hp : A.fifthLeft*A.fifthRight ∈ P.plane F G := he ▸
    (show A.fifth ∈ A.output from old_mem (new_mem _ _))
  have hq : A.sixthLeft*A.sixthRight ∈ P.plane F G := he ▸
    (show A.sixth ∈ A.output from new_mem _ _)
  have h₁ := hs.position_cases (P := P) (p := A.fifthLeft) (q := A.fifthRight)
    (hv.symm ▸ A.a) (hv.symm ▸ A.b) A.high.1 hp
  have h₂ := hs.position_cases (P := P) (p := A.sixthLeft) (q := A.sixthRight)
    (hv.symm ▸ hd.1) (hv.symm ▸ hd.2) A.high.2.1 hq
  rcases h₁ with hi|hi <;> rcases h₂ with hj|hj
  · exact Or.inl (high_separated hi hj A.independent)
  · exact Or.inr ⟨hi.imp (fun _ h => h.1),hj.1⟩
  · exact Or.inr ⟨hj.imp (fun _ h => h.1),hi.1⟩
  exact (A.independent (by rw [headMinor,hi.2,hj.2,zero_mul,mul_zero,sub_zero])).elim

theorem OrdinaryPair.chart (h : OrdinaryPair F G) (hs : StandardPair F G)
    (hc : F.coeff 23 = 0) :
    ∃ P : Prefix, P.V = recoveredSpace F G ∧ ChartPair P F G := by
  obtain ⟨V,A,hf,hg,ht,hd⟩ := h
  have hz := (A.center (by omega) hf hg hs hc).1
  obtain ⟨P,hp⟩ := A.prefixData.as_prefix (A.third_eight ht) ht hz
  exact ⟨P,hp.trans (A.recovery ht hd hf hg hs hc).symm,A.chart hd hf hg hs hp⟩

end
end StructureCompetition.PencilSelection
