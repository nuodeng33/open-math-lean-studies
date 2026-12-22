module

public import StructureCompetition.PencilSelection.LiftTwenty

/-!
# The real two-position chart with translations, scalings and old readouts

PAIR-OBSTRUCTION.md §5. Both marks have monic twelve-degree
operands from the same four-gate prefix. Restoring any nonzero
output scale and any common input translation gives an actual
polynomial of degree forty-four.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def MarkedOutput (p : ℝ[X]) : Prop :=
  ∃ (P : Prefix) (F G z : ℝ[X]) (a t : ℝ), StandardPair F G ∧ separated P F G 0 ∧
    z ∈ P.V ∧ a ≠ 0 ∧ p = taylor t (C a*(F*G)+z)

def markedImage : Set Ambient := {x | ∃ p, MarkedOutput p ∧ coefficients p = x}

variable {P : Prefix} {F G p z D : ℝ[X]} {s e a t : ℝ}

theorem MarkedOutput.actual (h : MarkedOutput p) :
    p.natDegree = 44 ∧ ∃ V, Program initial 7 V ∧ p ∈ V := by
  obtain ⟨P,F,G,z,a,t,hs,hm,hz,ha,rfl⟩ := h
  have hu := compose_program (program_V P) (program_separated P hm)
  have hv := hu.gate (plane_left P F G) (plane_right P F G)
  have he : C a*(F*G)+z ∈ augment (P.plane F G) (F*G) :=
    (augment _ _).add_mem (mul_C_mem _ (new_mem _ _)) (old_mem (V_le_plane _ _ _ hz))
  exact ⟨(natDegree_taylor ..).trans (hs.product_degree ha (bounded_V P _ hz)),
    _,hv.translate t,Submodule.mem_map_of_mem he⟩

theorem marked_actual : markedImage ⊆ allSevenImage := by
  rintro _ ⟨p,hp,rfl⟩
  exact ⟨p,hp.actual.1,hp.actual.2,rfl⟩

theorem StandardPair.lift (hs : StandardPair F G) (hd : D.natDegree ≤ 20)
    (hk : (liftSecond G D e).coeff 20 ≠ 0) (s : ℝ) :
    StandardPair (liftFirst F D s e) (monicAt 20 (liftSecond G D e)) := by
  have hb : (C e*D).natDegree ≤ 20 := (natDegree_C_mul_le ..).trans hd
  have ht : (C s*(C e*D)).natDegree < F.natDegree :=
    ((natDegree_C_mul_le ..).trans hb).trans_lt (by rw [hs.deg1];decide)
  obtain ⟨hm,he⟩ := monicAt_degree hk ((natDegree_add_le ..).trans (max_le hs.deg2.le hb))
  exact ⟨hs.first.sub_of_left (degree_lt_degree ht),
    (natDegree_sub_eq_left_of_natDegree_lt ht).trans hs.deg1,hm,he⟩

theorem marked_of_lift (hs : StandardPair F G) (hd : D.natDegree ≤ 20)
    (hk : (liftSecond G D e).coeff 20 ≠ 0) (hz : z ∈ P.V) (ha : a ≠ 0) (t : ℝ)
    (hm : separated P (liftFirst F D s e) (monicAt 20 (liftSecond G D e)) 0) :
    MarkedOutput (taylor t (C a*(liftFirst F D s e*liftSecond G D e)+z)) := by
  let k := (liftSecond G D e).coeff 20
  refine ⟨P,_,_,z,a*k,t,hs.lift hd hk s,hm,hz,mul_ne_zero ha hk,?_⟩
  have hc : C k*monicAt 20 (liftSecond G D e) = liftSecond G D e := by
    rw [monicAt,← mul_assoc,← map_mul,mul_inv_cancel₀ hk,map_one,one_mul]
  rw [map_mul,mul_assoc (C a),mul_left_comm (C k),hc]

end
end StructureCompetition.PencilSelection
