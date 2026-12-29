module

public import RankCompetition.NR01.GaleEightSound
public import RankCompetition.NR01.GaleEightDistance

/-! A verified terminal witness contradicts the singleton inequality
of a polygon pattern, for every order at least seventeen. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Small

namespace Metric

variable {n i j w a : ℕ} [NeZero n] {z : Roster} {f : Fin n → Face 8}

theorem difference (x y : ℕ) :
    decode 8 (x &&& (y ^^^ 255)) = decode 8 x \ decode 8 y := by
  ext u
  have hu : (255:ℕ).testBit u.val := by
    change ((2:ℕ)^8-1).testBit u.val = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true u.isLt]
  simp only [decoded_bit,mem_sdiff,Nat.testBit_and,Nat.testBit_xor,hu,Bool.xor_true,
    Bool.and_eq_true,Bool.not_eq_true',Bool.not_eq_true]

variable (hn : 17 ≤ n) (hf : Pattern z f) (hw : Path.Written (position z f) 16 w)

include hn hf hw

theorem singleton (hi : i ≤ 16) (hj : j < 16) (ha : a < 8)
    (h : Run.alone z.bag w i j a) :
    f ⟨i,by omega⟩ \ change f ⟨j,by omega⟩ = {⟨a,ha⟩} := by
  have he := beq_iff_eq.mp h
  have ht (r : ℕ) (hr : r ≤ 16) :
      Run.face z.bag w r = z.entry (position z f r) := by
    rw [Run.face,hw r hr]
    rfl
  change (Run.face z.bag w i &&& ((Run.face z.bag w j ||| Run.face z.bag w (j+1)) ^^^ 255)) =
    (1 <<< a) at he
  rw [ht i hi,ht j hj.le,ht (j+1) hj] at he
  rw [hf.nearby (by omega : j+1 < n),(hf.selected (by omega : i < n)).2,
    ← difference,he]
  exact decoded_single ⟨a,ha⟩

theorem no_witness {r : Run.Clue} (h : Run.witness z.bag w r) : False := by
  simp only [Run.witness,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hi,hj,hk,hl,ha⟩,ht⟩,hu⟩,hv⟩ := h
  have hs := hf.singleton _ _ _ _ _ (singleton hn hf hw hi hj ha hu)
    (singleton hn hf hw hk hl ha hv)
  exact (contradiction hn (j:=⟨r.j,by omega⟩) (l:=⟨r.l,by omega⟩)
    (i:=⟨r.i,by omega⟩) (k:=⟨r.k,by omega⟩) (by exact Nat.lt_of_le_of_lt hj (by omega))
    (by exact Nat.lt_of_le_of_lt hl (by omega)) ht).not_ge hs

end Metric

theorem ruled_out {n q : ℕ} [NeZero n] {z : Roster} {b : Run.Board} {hints : List Run.Clue}
    (hn : 17 ≤ n) (hv : validSmall 8 z q) (he : Path.agrees b (tape z q) z.size)
    (hc : Path.FirstStep b z.size 15 (Run.finish z.bag hints)) :
    ¬ Occurs n 8 z := by
  intro ho
  obtain ⟨f,w,hf,hh,hw⟩ := terminal hn hv he hc ho
  obtain ⟨r,_,hr⟩ := List.any_eq_true.mp hh
  exact Metric.no_witness hn hf hw hr

end RankCompetition.NR01.Gale.Small
