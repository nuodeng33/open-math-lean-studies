module

public import StructureCompetition.PencilSelection.RecoverPrefix

/-!
# Continuous recovery of both original factors of the twelve

PAIR-OBSTRUCTION.md §4. The ten-row recovery gives all eight
coefficients when h is nonzero, and gives the same representative
after any allowed old shifts or change of first position.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G v w : ℝ[X]} {p q : ℕ → ℝ[X]}

theorem recover_prefix_shift (hs : StandardPair F G)
    (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) (hh : P.h ≠ 0)
    (hv : v ∈ P.V) (hw : w ∈ P.V) (b : ℝ) :
    recoveredPrefix (F+C b*G+v) (G+w) = P := by
  obtain ⟨h₁,h₂⟩ := shifted_leading hs.first hs.deg1 hs.deg2 hv b
  have hl : w.natDegree < G.natDegree := (bounded_V _ _ hw).trans_lt (by rw [hs.deg2];decide)
  have h₃ := hs.second.add_of_left (degree_lt_degree hl)
  have h₄ := (natDegree_add_eq_left_of_natDegree_lt hl).trans hs.deg2
  have h₅ := (P.V*P.V).add_mem ((P.V*P.V).add_mem hf (mul_C_mem b hg)) (V_le_V_square P hv)
  exact recover_prefix ⟨h₁,h₂,h₃,h₄⟩ h₅ ((P.V*P.V).add_mem hg (V_le_V_square P hw)) hh

def PrefixLimit (B : ℕ → Prefix) (P : Prefix) :=
  CoeffLimit (fun n => (B n).H) P.H ∧ CoeffLimit (fun n => (B n).L) P.L

theorem representative_limit (hs : StandardPair F G)
    (hf : F ∈ P.V*P.V) (hg : G ∈ P.V*P.V) (hh : P.h ≠ 0)
    (hp : CoeffLimit p F) (hq : CoeffLimit q G) :
    PrefixLimit (fun n => recoveredPrefix (p n) (q n)) P := by
  obtain ⟨hH,hT⟩ := recovery_limits hp hq
  let A := recoveredTable F G
  have hz : A.res ≠ 0 := by rw [show A=P.table from recoveredTable_eq hs hf hg,P.table_res];exact hh
  have hu := hH 6
  have hv := hH 5
  have hw := hH 3
  have hd := (hT 10).sub hu
  have he := (hT 9).sub hv
  have hr := ((hw.sub (hu.mul he)).sub (hv.mul hd)).add (((hd.const_mul 2).mul he))
  have h₁ := ((hT 5).sub (hw.mul hd)).add ((hu.mul hv).mul hd)
  have h₂ := ((hT 6).sub (hv.mul he)).add ((hu.pow 2).mul hd)
  have h₄ := (((hd.mul h₁).add (he.mul h₂)).sub ((hu.mul hd).mul hw)).sub (hT 3)
  have h₅ := h₄.div hr hz
  have h₆ := h₂.sub ((hd.sub hu).mul h₅)
  have h₇ := h₁.sub ((he.sub hv).mul h₅)
  have ht : PrefixLimit (fun n => recoveredPrefix (p n) (q n)) (recoveredPrefix F G) := by
    let Xn (i : ℕ) := limit_const (X^i)
    refine ⟨?_,(Xn 4).add (((Xn 2).C_mul hd).add ((limit_const X).C_mul he))⟩
    exact (Xn 8).add (((((((Xn 6).C_mul hu).add ((Xn 5).C_mul hv)).add
      ((Xn 4).C_mul h₅)).add ((Xn 3).C_mul hw)).add ((Xn 2).C_mul h₆)).add
      ((limit_const X).C_mul h₇))
  rwa [recover_prefix hs hf hg hh] at ht

end
end StructureCompetition.PencilSelection
