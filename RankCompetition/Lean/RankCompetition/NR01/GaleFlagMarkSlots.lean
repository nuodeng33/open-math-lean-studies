module

public import RankCompetition.NR01.GaleFlagWitness
public import RankCompetition.NR01.GaleFlagCycle
public import RankCompetition.NR01.GaleMarks
public import RankCompetition.NR01.TransferNineCoordinates

/-!
# Matching exact polygon labels with the rotated cycle
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

open Minor

variable {V W : Submodule ℝ E} {u v b c : E} {n L : ℕ} [NeZero L] {p : Pair n 9}

theorem support_decode (π : Equiv.Perm (Fin 9)) (x : Slice.Points V b) :
    (unpack (Nine.supportCode π x)).image π.symm = support x.val := by
  ext k
  rw [mem_image,mem_support,← Nine.support_bit π x k]
  constructor
  · rintro ⟨i,hi,he⟩
    rw [← he,π.apply_symm_apply]
    exact in_unpack.mp hi
  intro h
  exact ⟨π k,in_unpack.mpr h,π.symm_apply_apply k⟩

theorem mark_slots (C : Cycle V W u v b c L)
    (mx : Marks p V W u v b c) (my : Marks p.flip W V v u c b) (a : Fin L) :
    Puzzle p (fun i => support (C.X (a+i)).val) (fun i => support (C.Y (a+i)).val) := by
  obtain ⟨f,hf⟩ := mx
  obtain ⟨g,hg⟩ := my
  have hx : ∀ j, ∃ i, C.X (a+i) = f j := by
    intro j
    obtain ⟨y,hy⟩ := (hf j).2
    obtain ⟨s,hs⟩ := C.coverX _ _ hy
    exact ⟨s-a,by rw [show a+(s-a)=s by abel,hs]⟩
  have hy : ∀ j, ∃ i, C.Y (a+i) = g j := by
    intro j
    obtain ⟨x,hx⟩ := (hg j).2
    obtain ⟨s,hs⟩ := C.coverY _ _ hx.symm
    exact ⟨s-a,by rw [show a+(s-a)=s by abel,hs]⟩
  choose r hr using hx
  choose s hs using hy
  have hir : Function.Injective r := fun i j e => f.injective (by rw [← hr,← hr,e])
  have his : Function.Injective s := fun i j e => g.injective (by rw [← hs,← hs,e])
  refine ⟨fun i => (C.touch _ _).mpr (.inl rfl),?_,⟨r,hir⟩,⟨s,his⟩,?_,?_⟩
  · intro i
    exact (C.touch _ _).mpr (.inr (add_assoc a i 1).symm)
  · intro j
    change Labeled p j (support (C.X (a+r j)).val)
    rw [hr]
    exact (hf j).1
  intro j
  change Labeled p.flip j (support (C.Y (a+s j)).val)
  rw [hs]
  exact (hg j).1

theorem terminal_marks (C : Cycle V W u v b c L)
    (mx : Marks p V W u v b c) (my : Marks p.flip W V v u c b)
    (hn : 25 ≤ n) (π : Equiv.Perm (Fin 9)) (a : Fin L) (q : ℕ)
    (hx : ∀ i : Fin L, Bits.get 9 q (2*i.val) = Nine.supportCode π (C.X (a+i)))
    (hy : ∀ i : Fin L, Bits.get 9 q (2*i.val+1) = Nine.supportCode π (C.Y (a+i))) :
    ∀ h, witness q L h = false := by
  have he : decodedX (L:=L) π q = fun i => support (C.X (a+i)).val := by
    funext i
    rw [decodedX,xword,hx,support_decode]
  have he' : decodedY (L:=L) π q = fun i => support (C.Y (a+i)).val := by
    funext i
    rw [decodedY,yword,hy,support_decode]
  apply Minor.sound (p:=p) π hn
  rw [he,he']
  exact mark_slots C mx my a


end RankCompetition.NR01.Gale.Flag
