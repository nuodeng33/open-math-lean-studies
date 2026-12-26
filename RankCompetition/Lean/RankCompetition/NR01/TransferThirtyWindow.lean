module

public import RankCompetition.NR01.TransferThirtyGate
public import RankCompetition.NR01.TransferThirtyCount
public import RankCompetition.NR01.TransferThirtyAngles

/-! When the next index leaves the block, the newly active
label is absent at every position of the block. Moving by
that label at any of those positions gives a ratio test. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical

namespace RankCompetition.NR01.Odd.Thirty

variable {F : System} {i j z w : Site} {l : Label}

namespace Block

variable (P : Block F)

lemma cut (hz : F.Y.Step 0 z (P.tag 0)) : 1 ∈ P.C ↔ z = 29 := by
  constructor
  · intro h
    have ht : (29:Site) ≤ z := P.last hz (P.sparse h (Or.inl (by decide)))
    apply Fin.ext
    rw [Fin.le_def] at ht
    change 29 ≤ z.val at ht
    change z.val = 29
    omega
  rintro rfl
  obtain ⟨k,_,_,hk,_,hs⟩ := P.gate hz
  have hh := P.along P.zero (P.member hz) hs
  rw [F.Y.off.mp hk,mul_zero,add_zero,zero_add,
    (zeros _).mpr (Or.inl (by decide)),factor,eq_comm,mul_eq_zero] at hh
  have hn : value 29 ≠ 0 := fun h => (by decide : ¬((29:Site) = 0 ∨ 29 = (1:Site))) ((zeros _).mp h)
  have hl : F.X.val 1 (P.tag 0) = 0 :=
    (div_eq_zero_iff.mp (hh.resolve_right hn)).resolve_right (F.X.on.mp (P.tag_mem P.zero))
  by_contra h
  exact (F.X.on.mp (P.kept P.zero h hs)) hl

lemma missing (hn : 1 ∉ P.C) (hx : l ∉ F.X.mask 0) (hy : l ∉ F.Y.mask 0)
    (hi : i ∈ P.C) : l ∉ F.X.mask i := by
  intro h
  rw [(P.tagged hi).2] at h
  have he : l = P.tag i :=
    (mem_insert.mp h).resolve_right fun h => hx ((mem_common.mp P.zero) h)
  rcases (P.inactive hi P.pair.1).mp (he ▸ hy) with ht|ht <;> rw [add_zero] at ht
  · exact hx (ht ▸ he.symm ▸ P.tag_mem hi)
  exact hn (ht ▸ hi)

lemma aligned_move (hz : F.Y.Step 0 z (P.tag 0)) (hy : l ∉ F.Y.mask 0)
    (hy' : l ∉ F.Y.mask z) (hi : i ∈ P.C) (hs : F.X.Step i w l) :
    alike z.val i.val w.val = true := by
  have hu := P.along hi P.pair.1 hs
  have hv := P.along hi (P.member hz) hs
  rw [F.Y.off.mp hy,mul_zero,add_zero,add_zero,add_zero] at hu
  rw [F.Y.off.mp hy',mul_zero,add_zero] at hv
  apply aligned
  rw [hu,hv]
  ring

lemma mate_all (hn : 1 ∉ P.C) (hz : F.Y.Step 0 z (P.tag 0)) (hi : i ∈ P.C) :
    mate z.val i.val = true := by
  obtain ⟨k,hx,hy,hy',_,_⟩ := P.gate hz
  obtain ⟨w,hs⟩ := F.X.next (P.missing hn hx hy hi)
  exact paired hs.ne (P.aligned_move hz hy hy' hi hs)

lemma limit (hn : 1 ∉ P.C) (hz : F.Y.Step 0 z (P.tag 0)) (hi : i ∈ P.C) (hne : i ≠ 0) :
    31 ≤ i.val + z.val := by
  have ht : 1-i ∈ P.D := P.sparse hi (Or.inr (by abel))
  have hh : (1-i).val ≤ z.val := P.last hz ht
  have hu : i ≠ 1 := fun e => hn (e ▸ hi)
  rw [Fin.val_sub] at hh
  change (30-i.val+1)%30 ≤ z.val at hh
  have hne' : i.val ≠ 0 := fun h => hne (Fin.ext h)
  have hu' : i.val ≠ 1 := fun h => hu (Fin.ext h)
  omega

def Touch := ∃ i ∈ P.C, i+1 ∈ P.C

lemma short (hp : P.Touch) (hn : 1 ∉ P.C) (hz : F.Y.Step 0 z (P.tag 0)) :
    z.val ≤ 15 := by
  obtain ⟨i,hi,hj⟩ := hp
  have hne : i ≠ 0 := by rintro rfl;rw [zero_add] at hj;exact hn hj
  have hzz : z ≠ 29 := fun e => hn ((P.cut hz).mpr e)
  have hzz' : z.val ≠ 29 := fun h => hzz (Fin.ext h)
  apply edge_limit (by omega : z.val ≤ 28) i.isLt (P.limit hn hz hi hne) (P.mate_all hn hz hi)
  by_cases he : i.val = 29
  · exact .inl he
  have hh := P.mate_all hn hz hj
  rw [Fin.val_add,show (1:Site).val = 1 by rfl,Nat.mod_eq_of_lt (by omega : i.val+1 < 30)] at hh
  exact .inr hh

end Block

end RankCompetition.NR01.Odd.Thirty
