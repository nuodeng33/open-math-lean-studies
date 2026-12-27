module

public import RankCompetition.NR01.GaleFlagTileTest

/-!
# A constant-size obstruction for an alternating word of supports
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Minor

variable {L : ℕ} [NeZero L] {q : ℕ} {r s t : Tile L}

def readTile (L : ℕ) [NeZero L] (h : ℕ) : Tile L :=
  ⟨Fin.ofNat L (h%32),Fin.ofNat L ((h >>> 5)%32),Fin.ofNat L ((h >>> 10)%32),
    Fin.ofNat L ((h >>> 15)%32),Fin.ofNat 9 ((h >>> 20)%16)⟩

def xword (q : ℕ) (i : Fin L) := Bits.get 9 q (2*i.val)
def yword (q : ℕ) (i : Fin L) := Bits.get 9 q (2*i.val+1)

def one (q : ℕ) (r : Tile L) : Bool :=
  ((r.a != r.b) && (r.a != r.b+1) && (r.b != r.a+1)) &&
  ((r.i != r.j) && (r.i != r.j+1) && (r.j != r.i+1)) &&
  rectTest (xword q r.a) (xword q r.b) (yword q r.i) (yword q r.j) r.k

def triple (q : ℕ) (r s t : Tile 26) : Bool :=
  ((r.b == r.a+1+1+1) && (r.j == r.i+1+1+1)) &&
  (one q r && one q s && one q t) &&
  (r.apartTest s && r.apartTest t && s.apartTest t)

end Minor

open Minor

/-- Each 24-bit field gives two X positions, two Y positions and a common label.
Order 26 checks three disjoint rectangles, the first with each cyclic gap three. -/
def witness (q L h : ℕ) : Bool :=
  if L = 25 then Minor.one q (readTile 25 h)
  else if L = 26 then triple q (readTile 26 h) (readTile 26 (h >>> 24)) (readTile 26 (h >>> 48))
  else false

namespace Minor

variable {L : ℕ} [NeZero L] {q : ℕ} {r : Tile L} (π : Equiv.Perm Label)

def decodedX (q : ℕ) (i : Fin L) := (unpack (xword q i)).image π.symm
def decodedY (q : ℕ) (i : Fin L) := (unpack (yword q i)).image π.symm

theorem rename_full {S S' T T' : Face} (h : FullRect S S' T T') :
    FullRect (S.image π) (S'.image π) (T.image π) (T'.image π) := by
  obtain ⟨k,h₁,h₂,h₃,h₄,hk⟩ := h
  refine ⟨π k,mem_image_of_mem π h₁,mem_image_of_mem π h₂,
    mem_image_of_mem π h₃,mem_image_of_mem π h₄,?_⟩
  rw [← image_union,← image_union]
  intro t ht
  obtain ⟨h₅,h₆⟩ := mem_inter.mp ht
  obtain ⟨u,hu,rfl⟩ := mem_image.mp h₅
  obtain ⟨v,hv,e⟩ := mem_image.mp h₆
  have he := π.injective e
  subst v
  exact mem_singleton.mpr (congrArg π (mem_singleton.mp (hk (mem_inter.mpr ⟨hu,hv⟩))))

theorem one_sound (h : one q r) :
    Tile.valid (decodedX π q) (decodedY π q) r := by
  simp only [one,Bool.and_eq_true,bne_iff_ne] at h
  exact ⟨⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2⟩,⟨h.1.2.1.1,h.1.2.1.2,h.1.2.2⟩,
    rename_full π.symm (rectTest_sound h.2)⟩

theorem three_sound {r s t : Tile 26} (h : triple q r s t) :
    Tile.three (L:=26) (decodedX π q) (decodedY π q) ∧
    TwentySix.Skip (decodedX π q) (decodedY π q) := by
  simp only [triple,Bool.and_eq_true,beq_iff_eq] at h
  have hr := one_sound π h.1.2.1.1
  refine ⟨⟨r,s,t,hr,one_sound π h.1.2.1.2,one_sound π h.1.2.2,
    Tile.apart_sound h.2.1.1,Tile.apart_sound h.2.1.2,Tile.apart_sound h.2.2⟩,r.a,r.i,?_⟩
  rw [← h.1.1.1,← h.1.1.2]
  exact hr.2.2.single

theorem sound {n : ℕ} {p : Pair n 9} (hn : 25 ≤ n)
    (hp : Puzzle (L:=L) p (decodedX π q) (decodedY π q)) (h : ℕ) :
    witness q L h = false := by
  rw [witness]
  split
  · subst L
    apply Bool.eq_false_iff.mpr
    exact fun he => no_twenty_five hn hp (one_sound π he)
  split
  · subst L
    apply Bool.eq_false_iff.mpr
    intro he
    have hs := three_sound π he
    exact no_twenty_six hn hp hs.1 hs.2
  rfl

end Minor


end RankCompetition.NR01.Gale.Flag
