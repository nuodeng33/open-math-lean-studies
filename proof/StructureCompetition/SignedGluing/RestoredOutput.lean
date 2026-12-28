module

public import StructureCompetition.SignedGluing.ScalarLift

/-!
# Direct realization in the dominant degree-forty-four chart

SIGNED-GLUING.md §4. Keep the computed twenty before rescaling.
When its leading row is nonzero, rescale the two prescribed positions
by the same nonzero number.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G p q w : ℝ[X]} {s t : ℝ}

theorem separated_output (hm : F.Monic) (hd : F.natDegree = 24) (hc : G.natDegree ≤ 20)
    (hk : G.coeff 20 ≠ 0) (hs : separated P F G 0) (hw : w ∈ P.V) :
    MarkedOutput (F*G+w) := by
  obtain ⟨hg,he⟩ := monicAt_degree hk hc
  have hz : C (G.coeff 20)*monicAt 20 G = G := by
    rw [monicAt,← mul_assoc,← map_mul,mul_inv_cancel₀ hk,map_one,one_mul]
  have lift (r : ℝ) (h : mark P F G r) :
      mark P F (monicAt 20 G) (r*G.coeff 20) := by
    change MarkValue P (F+C (r*G.coeff 20)*monicAt 20 G)
    rw [map_mul,mul_assoc,hz]
    exact h
  obtain ⟨s,t,hn,_,ha,hb⟩ := hs
  have hd' := (mul_left_inj' hk).ne.mpr hn
  refine ⟨P,F,monicAt 20 G,w,G.coeff 20,0,⟨hm,hd,hg,he⟩,
    ⟨_,_,hd',abs_pos.mpr (sub_ne_zero.mpr hd'),lift s ha,lift t hb⟩,hw,hk,?_⟩
  rw [taylor_zero,mul_left_comm (C (G.coeff 20)),hz]

theorem recovered_output (hn : s ≠ t) (hp : MarkValue P p) (hq : MarkValue P q)
    (hk : (recoverG s t p q).coeff 20 ≠ 0) (hw : w ∈ P.V) :
    MarkedOutput (recoverF s t p q * recoverG s t p q + w) := by
  obtain ⟨hm,hd,hc⟩ := recovered_degrees s t hp hq
  exact separated_output hm hd hc hk (recover_marks hn hp hq) hw

theorem over_upper {x : TrialSpace} (h : overPrefix P x) : MarkValue P (upper x) := by
  obtain ⟨p,_,hp,_,rfl⟩ := h
  rwa [upper_packed (hp.monic.2.trans_le (by decide : 24 ≤ 64))]

end
end StructureCompetition.SignedGluing
