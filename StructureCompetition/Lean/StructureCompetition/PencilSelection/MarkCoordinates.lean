module

public import StructureCompetition.PencilSelection.MarkPath

/-!
# Restoring a normalized pair from its two marked values

PAIR-OBSTRUCTION.md §6. The difference in row twenty of the
true marks provides the normalization. It can vanish between
the endpoints, so no global division along the segment is used.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def markGap (a b : ℝ[X]) := (b-a).coeff 20
def markSecond (a b : ℝ[X]) := monicAt 20 (b-a)
def markFirst (a b : ℝ[X]) (s : ℝ) := a-C s*markSecond a b

structure ExactMarks (P : Prefix) (F G : ℝ[X]) : Prop where
  standard : StandardPair F G
  first : F ∈ P.V*P.V
  second : G ∈ P.V*P.V
  sep : separated P F G 0

variable {P : Prefix} {F G a b : ℝ[X]} {s t : ℝ}

theorem mark_recovery (hs : StandardPair F G) (hn : s ≠ t) :
    let a := F+C s*G
    let b := F+C t*G
    markGap a b = t-s ∧ markFirst a b s = F ∧ markSecond a b = G := by
  dsimp only
  have he : F+C t*G-(F+C s*G) = C (t-s)*G := by rw [map_sub]; ring
  have hh : (F+C t*G-(F+C s*G)).coeff 20 = t-s := by
    rw [he,coeff_C_mul,hs.topG,mul_one]
  have hx : markSecond (F+C s*G) (F+C t*G) = G := by
    rw [markSecond,monicAt,hh,he,← mul_assoc,← map_mul,
      inv_mul_cancel₀ (sub_ne_zero.mpr hn.symm),map_one,one_mul]
  exact ⟨hh,by rw [markFirst,hx,add_sub_cancel_right],hx⟩

theorem MarkValue.restore (ha : MarkValue P a) (hb : MarkValue P b)
    (hn : markGap a b ≠ 0) (s : ℝ) : ExactMarks P (markFirst a b s) (markSecond a b) := by
  have hk : (b-a).coeff 20 ≠ 0 := hn
  obtain ⟨hm,hd⟩ := monicAt_degree hk (ha.drop hb)
  have ht : (C s*markSecond a b).natDegree < a.natDegree :=
    ((natDegree_C_mul_le ..).trans hd.le).trans_lt (by rw [ha.monic.2];decide)
  have hs : StandardPair (markFirst a b s) (markSecond a b) :=
    ⟨ha.monic.1.sub_of_left (degree_lt_degree ht),
      (natDegree_sub_eq_left_of_natDegree_lt ht).trans ha.monic.2,hm,hd⟩
  have hg : markSecond a b ∈ P.V*P.V :=
    mul_C_mem _ ((P.V*P.V).sub_mem hb.square ha.square)
  have he : s ≠ s+markGap a b := by simpa using hn
  refine ⟨hs,(P.V*P.V).sub_mem ha.square (mul_C_mem _ hg),hg,
    s,s+markGap a b,he,abs_pos.mpr (sub_ne_zero.mpr he),?_,?_⟩
  · change MarkValue P (markFirst a b s + C s*markSecond a b)
    rwa [markFirst,sub_add_cancel]
  have hz : C (markGap a b)*markSecond a b = b-a := by
    rw [markSecond,monicAt,markGap,← mul_assoc,← map_mul,mul_inv_cancel₀ hk,map_one,one_mul]
  change MarkValue P (markFirst a b s+C (s+markGap a b)*markSecond a b)
  rw [markFirst,map_add,add_mul,hz,← add_assoc,sub_add_cancel,add_sub_cancel]
  exact hb

theorem genuine_restore :
    markGap genuineF (genuineF+genuineG) = 1 ∧
    markFirst genuineF (genuineF+genuineG) 0 = genuineF ∧
    markSecond genuineF (genuineF+genuineG) = genuineG := by
  simpa using mark_recovery genuine_standard (show (0:ℝ) ≠ 1 by norm_num)

theorem ExactMarks.joint (h : ExactMarks P F G) : Joint24 F G :=
  ⟨h.standard.deg1.le,h.standard.deg2.trans_le (by decide),_,
    compose_program (program_V P) (program_separated P h.sep),
    plane_left P F G,plane_right P F G⟩

end
end StructureCompetition.PencilSelection
