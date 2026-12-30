import KSFinalSfBatch

namespace KSFinal
noncomputable section
namespace Surface
open CellCost Dyadic.Fermat Dyadic.Fermat.Letter

variable {a : ℕ}

/-- One internal node at each level, with coordinate zero. -/
def depth (r : ℕ) := 2*r+2
def axis (r e : ℕ) : Key (depth r) :=
  ⟨⟨min e (2*r+1),by unfold depth;omega⟩,⟨0,by positivity⟩⟩

theorem axis_level (r e : ℕ) (h : e<2*r+2) : (axis r e).1.val=e := min_eq_left (by omega)

theorem next_axis (r e : ℕ) (h : e<2*r+1) : Up (axis r e) (axis r (e+1)) := by
  constructor
  · rw [axis_level _ _ (by omega),axis_level _ _ (by omega)]
  exact Nat.zero_mod _

abbrev Tag (r : ℕ) := Fin (r+2)
def rod (r e : ℕ) : Value (depth r) := unit (axis r e) false

def tile (r : ℕ) (i : Tag r) :=
  if i.val=0 then rod r 0 else if i.val=r+1 then rod r (2*r+1)
  else rod r (2*i.val-1)+rod r (2*i.val)

def twin (r : ℕ) (j : Fin (r+1)) := rod r (2*j.val)+rod r (2*j.val+1)

theorem bar (r e : ℕ) :
    ∃ S : Word, S.card=4 ∧ Build (depth r) S 1 ∧ signal (depth r) S=rod r e :=
  ⟨gate (axis r e) false,by simp [gate_eq,fork_size,atom],simple _ _,unit_read _ _⟩

theorem tile_exists (r : ℕ) (i : Tag r) :
    ∃ S : Word, S.card=4 ∧ Build (depth r) S 1 ∧ signal (depth r) S=tile r i := by
  unfold tile
  split
  · exact bar _ _
  split
  · exact bar _ _
  have h : i.val<r+2 := i.isLt
  have he := next_axis r (2*i.val-1) (by omega)
  rw [show 2*i.val-1+1=2*i.val by omega] at he
  exact fuse he false

theorem twin_exists (r : ℕ) (i : Fin (r+1)) :
    ∃ S : Word, S.card=4 ∧ Build (depth r) S 1 ∧ signal (depth r) S=twin r i :=
  fuse (next_axis r (2*i.val) (by omega)) false

def Family (r : ℕ) (W : Tag r → Word) := ∀ i, (W i).card=4 ∧ Build (depth r) (W i) 1 ∧
    signal (depth r) (W i)=tile r i

theorem family_exists (r : ℕ) : ∃ W, Family r W := by
  choose W h using tile_exists r
  exact ⟨W,h⟩

end Surface
end
end KSFinal
