module

public import StructureCompetition.PencilSelection.PolarFrame

/-!
# The polar chart gives two distinct marked positions

CUBIC-LINE.md (2)–(3). The two finite positions are 2t−b
and −2t−b. The scale of the lower factor is fixed by the
leading coefficient of R.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {m N R K F G p : ℝ[X]} {t b : ℝ}

theorem PolarFrame.upper (h : PolarFrame P m N R K t) (b : ℝ) :
    StandardPair (polarA P m N R K t+C b*polarB P m N R K) (polarB P m N R K) := by
  have he : MarkValue P (polarProduct P m N R K t) := by
    obtain ⟨p,hp,q,hq,hm,hn,hprod⟩ := h.genuine t
    exact ⟨p,hp,q,hq,hm,hn,by rw [hprod,sub_self]; exact P.V.zero_mem⟩
  obtain ⟨hm,hd⟩ := he.monic
  have hl := h.lower
  have ht : (C (b-2*t)*polarB P m N R K).natDegree < (polarProduct P m N R K t).natDegree :=
    ((natDegree_C_mul_le ..).trans hl.2.le).trans_lt (by rw [hd]; decide)
  rw [show polarA P m N R K t+C b*polarB P m N R K =
    polarProduct P m N R K t+C (b-2*t)*polarB P m N R K by rw [polar_plus,map_sub];ring]
  exact ⟨hm.add_of_left (degree_lt_degree ht),(natDegree_add_eq_left_of_natDegree_lt ht).trans hd,
    hl.1,hl.2⟩

theorem PolarFrame.marks (h : PolarFrame P m N R K t)
    (hf : F-polarA P m N R K t-C b*polarB P m N R K ∈ P.V)
    (hg : G-polarB P m N R K ∈ P.V) (s : ℝ)
    (he : polarProduct P m N R K s = polarA P m N R K t+C (2*s)*polarB P m N R K) :
    mark P F G (2*s-b) := by
  obtain ⟨p,hp,q,hq,hm,hn,hprod⟩ := h.genuine s
  refine ⟨p,hp,q,hq,hm,hn,?_⟩
  rw [hprod,he]
  convert P.V.add_mem hf (mul_C_mem (2*s-b) hg) using 1
  rw [map_sub]
  ring

theorem PolarPair.marked (h : PolarPair P F G) :
    StandardPair F G ∧ separated P F G 0 := by
  obtain ⟨m,N,R,K,t,b,h,hf,hg⟩ := h
  constructor
  · rw [sub_sub] at hf
    have he := (h.upper b).old hf hg
    rwa [add_sub_cancel,add_sub_cancel] at he
  have hn : 2*t-b ≠ 2*(-t)-b := by linarith only [h.positive]
  refine ⟨_,_,hn,abs_pos.mpr (sub_ne_zero.mpr hn),h.marks hf hg t (polar_plus ..),
    h.marks hf hg (-t) ?_⟩
  rw [polar_minus,mul_neg,map_neg,neg_mul,← sub_eq_add_neg]

def PolarOutput (p : ℝ[X]) : Prop :=
  ∃ (P : Prefix) (F G z : ℝ[X]) (a u : ℝ), PolarPair P F G ∧
    z ∈ P.V ∧ a ≠ 0 ∧ p = taylor u (C a*(F*G)+z)

theorem PolarOutput.marked (h : PolarOutput p) : MarkedOutput p := by
  obtain ⟨P,F,G,z,a,u,h,hz,ha,rfl⟩ := h
  exact ⟨P,F,G,z,a,u,h.marked.1,h.marked.2,hz,ha,rfl⟩

end
end StructureCompetition.PencilSelection
