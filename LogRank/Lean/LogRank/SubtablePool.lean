module

public import LogRank.SubtableIndex

/-! Families of rules for extending one player's sampled input set by unions and intersections. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {l : Fin m → X} {e : Fin m → Y}
    {S T : Finset (Fin m)} {a : Bool}

abbrev Reader (X : Type) (m : ℕ) := (Fin m → X) → Finset X

def leaf [Fintype X] (f : X → Y → Bool) (p : Bool × Index m d) : Reader X m :=
  fun s => hull f p.1 s (uses p.2)

def joinR (h : Bool) (p q : Reader X m) : Reader X m :=
  fun s => if h then p s ∪ q s else p s ∩ q s

def pair (p : Bool × Reader X m × Reader X m) : Reader X m :=
  joinR p.1 p.2.1 p.2.2

def pool [Fintype X] (f : X → Y → Bool) (m d : ℕ) : ℕ → Finset (Reader X m)
  | 0 => (univ : Finset (Bool × Index m d)).image (leaf f)
  | k+1 =>
    let D := pool f m d k
    (univ ×ˢ (D ×ˢ D)).image pair

theorem joined [Fintype X] (a : Bool) {p q : Reader X m}
    (hp : p ∈ pool f m d k) (hq : q ∈ pool f m d k) :
    joinR a p q ∈ pool f m d (k+1) := by
  rw [pool]
  exact mem_image.mpr ⟨(a,p,q),mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hp,hq⟩⟩,rfl⟩

theorem pad_reader [Fintype X] {p : Reader X m}
    (hp : p ∈ pool f m d 0) (k : ℕ) : p ∈ pool f m d k := by
  induction k with
  | zero => exact hp
  | succ n ih =>
    have he : joinR true p p = p := by funext s; simp [joinR]
    exact he ▸ joined true ih ih

def Reads (p : Reader X m) (k : ℕ) :=
  ∃ T : Finset (Fin m), T.card ≤ k ∧
    ∀ (l l' : Fin m → X), (∀ i ∈ T, l i = l' i) → p l = p l'

theorem leaf_reads [Fintype X] (f : X → Y → Bool) (p : Bool × Index m d) :
    Reads (leaf f p) d := by
  refine ⟨_,at_most p.2,fun l l' hh => ?_⟩
  ext x
  simp only [leaf,mem_hull]
  suffices ∀ y, (∀ i ∈ uses p.2, f (l i) y = p.1) ↔ (∀ i ∈ uses p.2, f (l' i) y = p.1) by
    simp_rw [this]
  exact fun y => ⟨fun H i hi => by rw [← hh i hi]; exact H i hi,
    fun H i hi => by rw [hh i hi]; exact H i hi⟩

end LogRank.Subtable
