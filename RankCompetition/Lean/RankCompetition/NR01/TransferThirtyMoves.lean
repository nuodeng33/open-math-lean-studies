module

public import RankCompetition.NR01.TransferThirtyTags

/-! A transverse move leaves only two active summands on
the opposite face. For two blocks meeting at the index-zero
incidence, the two moves determine a scalar identity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {i j w z : Site} {l : Label}

namespace Block
variable (P : Block F)

def factor (i w : Site) := F.X.val w (P.tag i) / F.X.val i (P.tag i)

lemma along (hi : i ∈ P.C) (hj : j ∈ P.D) (h : F.X.Step i w l) :
    value (w+j) = P.factor i w * value (i+j) + F.X.val w l * F.Y.val j l := by
  have hn : P.tag i ≠ l := fun e => h.1 (e ▸ P.tag_mem hi)
  have ht := F.X.on.mp (P.tag_mem hi)
  rw [P.single hi hj,factor,← mul_assoc,div_mul_cancel₀ _ ht,← F.matrix]
  have hs : ∑ a ∈ {P.tag i,l}, F.X.val w a*F.Y.val j a =
      ∑ a, F.X.val w a*F.Y.val j a := by
    apply sum_subset (subset_univ _)
    intro a _ ha
    by_cases he : a ∈ F.X.mask w
    · obtain hd := h.2.2 he
      rw [(P.tagged hi).2] at hd
      have hu : a ∈ P.base := by
        simp only [mem_insert,mem_singleton] at ha hd
        tauto
      rw [P.on_base hj hu,mul_zero]
    rw [F.X.off.mp he,zero_mul]
  rw [← hs,sum_pair hn]

lemma opposite {i j w : Site} (hi : i ∈ P.C)
    (hz : i+j = 0 ∨ i+j = 1) (h : F.Y.Step j w (P.tag i)) : w ∈ P.D := by
  apply mem_away.mpr
  refine disjoint_left.mpr fun a ha hb => ?_
  have he := (mem_insert.mp (h.2.2 hb)).resolve_left (fun e => (P.tagged hi).1 (e ▸ ha))
  exact disjoint_left.mp (mem_away.mp (P.sparse hi hz)) ha he

lemma advance : ∃ w, F.Y.Step 0 w (P.tag 0) :=
  F.Y.next ((P.inactive P.zero P.pair.1).mpr (Or.inl (zero_add _)))

lemma member (h : F.Y.Step 0 w (P.tag 0)) : w ∈ P.D :=
  P.opposite P.zero (Or.inl (zero_add _)) h

lemma beyond (h : F.Y.Step 0 w (P.tag 0)) : 1 < w.val := by
  have ht : ¬(0+w = 0 ∨ 0+w = 1) := fun he =>
    (P.inactive P.zero (P.member h)).mpr he h.2.1
  rw [zero_add] at ht
  have hw : w.val ≠ 0 := fun he => ht (Or.inl (Fin.ext he))
  have hw' : w.val ≠ 1 := fun he => ht (Or.inr (Fin.ext he))
  omega

lemma joint (Q : Block F.swap)
    (hw : F.X.Step 0 w (Q.tag 0)) (hz : F.Y.Step 0 z (P.tag 0)) :
    value (w+z) = P.factor 0 w*value z + Q.factor 0 z*value w := by
  have hh := P.along P.zero (P.member hz) hw
  have he := Q.single Q.zero (Q.member hw)
  rw [zero_add] at hh he
  have hn := F.Y.on.mp (Q.tag_mem Q.zero)
  rw [hh,he]
  change _ = _ + F.Y.val z (Q.tag 0) / F.Y.val 0 (Q.tag 0) *
    (F.Y.val 0 (Q.tag 0)*F.X.val w (Q.tag 0))
  rw [← mul_assoc _ (F.Y.val 0 _),div_mul_cancel₀ _ hn,mul_comm (F.Y.val z _)]

end Block

end RankCompetition.NR01.Odd.Thirty
