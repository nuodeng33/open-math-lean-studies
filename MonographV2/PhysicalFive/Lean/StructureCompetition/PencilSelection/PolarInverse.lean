module

public import StructureCompetition.PencilSelection.PolarSplit

/-!
# Two distinct marks recover the positive polar chart

CUBIC-LINE.md (2)–(3). Order the mark positions so s > r.
The quarter gap t = (s−r)/4 is positive. The input offsets
then recover the four polar vectors. The two remaining old
readouts are recovered by subtraction and division by s−r.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {P : Prefix} {F G u v m N R K p : ℝ[X]} {s r t : ℝ}

theorem marked_twenty (hs : StandardPair F G) (hu : u ∈ slots P) (hv : v ∈ slots P)
    (he : F+C s*G-(P.T+u)*(P.T+v) ∈ P.V) :
    F.coeff 20+s = (P.T*P.T).coeff 20 + (u.coeff 8+v.coeff 8) := by
  have hz := prefix_vanish he (by decide : 12 < 20)
  have hd := bounded_U P _ (slots_upper P hu)
  have hd' := bounded_U P _ (slots_upper P hv)
  have ht : P.T.coeff 12 = 1 := P.topBlock.2
  have hm : (u*v).coeff 20 = 0 := coeff_eq_zero_of_natDegree_lt
    ((natDegree_mul_le.trans (Nat.add_le_add hd hd')).trans_lt (by decide))
  have h₁ : (P.T*v).coeff 20 = v.coeff 8 := by
    rw [show 20=12+8 from rfl,coeff_mul_add_eq_of_natDegree_le (degree_T P).le hd',ht,one_mul]
  have h₂ : (u*P.T).coeff 20 = u.coeff 8 := by
    rw [show 20=8+12 from rfl,coeff_mul_add_eq_of_natDegree_le hd (degree_T P).le,ht,mul_one]
  rw [coeff_sub,coeff_add,coeff_C_mul,hs.topG,mul_one,add_mul,mul_add,mul_add,
    coeff_add,coeff_add,coeff_add,h₁,h₂,hm] at hz
  linarith only [hz]

theorem polar_old (ht : 4*t = s-r) (hn : r < s)
    (h₁ : F+C s*G-polarProduct P m N R K t ∈ P.V)
    (h₂ : F+C r*G-polarProduct P m N R K (-t) ∈ P.V) :
    F-polarA P m N R K t-C (2*t-s)*polarB P m N R K ∈ P.V ∧
    G-polarB P m N R K ∈ P.V := by
  rw [polar_plus] at h₁
  rw [polar_minus] at h₂
  have he : C (s-r) = (C (2*t)+C (2*t) : ℝ[X]) := by
    rw [← map_add,← ht]
    congr 1
    ring
  have hg : G-polarB P m N R K ∈ P.V := by
    apply remove_scalar_mem (sub_ne_zero.mpr hn.ne')
    convert P.V.sub_mem h₁ h₂ using 1
    rw [map_sub] at he ⊢
    linear_combination -polarB P m N R K*he
  refine ⟨?_,hg⟩
  convert P.V.sub_mem h₁ (mul_C_mem s hg) using 1
  rw [map_sub]
  ring

theorem polar_of_ordered (hs : StandardPair F G) (h₁ : mark P F G s)
    (h₂ : mark P F G r) (hn : r < s) : PolarPair P F G := by
  obtain ⟨u,hu,v,hv,he⟩ := mark_offsets h₁
  obtain ⟨w,hw,z,hz,hf⟩ := mark_offsets h₂
  let t := (s-r)/4
  have ht : 0 < t := div_pos (sub_pos.mpr hn) (by norm_num)
  have ha := marked_twenty hs hu hv he
  have hb := marked_twenty hs hw hz hf
  have heq : 4*t = s-r := by unfold t; ring
  obtain ⟨m,N,R,K,h,hp,hq⟩ := polar_split hu hv hw hz ht (by linarith only [ha,hb,heq])
  exact ⟨m,N,R,K,t,2*t-s,h,polar_old heq hn (by rwa [hp]) (by rwa [hq])⟩

theorem polar_pair_iff : PolarPair P F G ↔ StandardPair F G ∧ separated P F G 0 := by
  refine ⟨PolarPair.marked,?_⟩
  rintro ⟨hs,s,r,hn,_,h₁,h₂⟩
  rcases lt_or_gt_of_ne hn with h|h
  · exact polar_of_ordered hs h₂ h₁ h
  exact polar_of_ordered hs h₁ h₂ h

theorem polar_output_iff : PolarOutput p ↔ MarkedOutput p := by
  refine ⟨PolarOutput.marked,?_⟩
  rintro ⟨P,F,G,z,a,t,hs,hm,hz,ha,rfl⟩
  exact ⟨P,F,G,z,a,t,polar_pair_iff.mpr ⟨hs,hm⟩,hz,ha,rfl⟩

end
end StructureCompetition.PencilSelection
