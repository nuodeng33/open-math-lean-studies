import ShellSquare

namespace RootShell

abbrev V := Fin 46
structure Link where
  s : V
  t : V
  f : ℤ
deriving DecidableEq

def base : List Link :=
 [⟨0,13,77⟩,⟨0,15,1⟩,⟨0,17,1⟩,⟨1,12,22⟩,⟨1,14,12⟩,⟨1,20,1⟩,⟨2,21,1⟩,
  ⟨2,30,1⟩,⟨3,15,1⟩,⟨3,23,56⟩,⟨3,26,1⟩,⟨4,24,1⟩,⟨4,32,45⟩,⟨5,17,45⟩,
  ⟨5,28,12⟩,⟨5,29,1⟩,⟨6,24,1⟩,⟨6,25,1⟩,⟨7,12,1⟩,⟨7,22,12⟩,⟨7,29,1⟩,
  ⟨8,20,1⟩,⟨8,26,1⟩,⟨8,27,12⟩,⟨9,24,22⟩,⟨9,30,45⟩,⟨10,21,22⟩,⟨10,32,1⟩,
  ⟨11,21,1⟩,⟨11,25,45⟩,⟨12,9,33⟩,⟨12,44,12⟩,⟨13,9,45⟩,⟨13,10,22⟩,⟨13,37,1⟩,
  ⟨13,42,1⟩,⟨14,2,1⟩,⟨14,4,1⟩,⟨14,38,12⟩,⟨14,44,1⟩,⟨15,2,12⟩,⟨15,37,12⟩,
  ⟨16,0,45⟩,⟨16,1,1⟩,⟨16,36,1⟩,⟨16,41,1⟩,⟨17,4,56⟩,⟨17,42,12⟩,⟨18,1,22⟩,
  ⟨18,3,1⟩,⟨18,5,1⟩,⟨18,39,1⟩,⟨18,41,1⟩,⟨18,43,1⟩,⟨19,0,22⟩,⟨19,7,1⟩,
  ⟨19,8,1⟩,⟨19,36,1⟩,⟨19,40,1⟩,⟨19,45,1⟩,⟨20,10,12⟩,⟨20,38,1⟩,⟨22,2,1⟩,
  ⟨22,6,1⟩,⟨22,34,1⟩,⟨22,44,1⟩,⟨23,9,1⟩,⟨23,11,45⟩,⟨23,35,12⟩,⟨23,37,1⟩,
  ⟨26,6,12⟩,⟨26,35,1⟩,⟨27,4,1⟩,⟨27,11,1⟩,⟨27,35,1⟩,⟨27,38,1⟩,⟨28,6,1⟩,
  ⟨28,10,1⟩,⟨28,34,12⟩,⟨28,42,1⟩,⟨29,11,12⟩,⟨29,34,1⟩,⟨31,3,45⟩,⟨31,7,1⟩,
  ⟨31,39,1⟩,⟨31,45,1⟩,⟨33,5,45⟩,⟨33,8,1⟩,⟨33,40,1⟩,⟨33,43,1⟩,⟨34,21,1⟩,
  ⟨34,25,1⟩,⟨35,24,1⟩,⟨35,25,1⟩,⟨36,12,12⟩,⟨36,13,1⟩,⟨36,20,1⟩,⟨37,21,1⟩,
  ⟨37,30,1⟩,⟨38,21,1⟩,⟨38,32,1⟩,⟨39,12,1⟩,⟨39,23,12⟩,⟨39,29,1⟩,⟨40,17,12⟩,
  ⟨40,27,1⟩,⟨40,29,1⟩,⟨41,14,12⟩,⟨41,15,1⟩,⟨41,17,1⟩,⟨42,24,1⟩,⟨42,32,1⟩,
  ⟨43,20,1⟩,⟨43,26,1⟩,⟨43,28,12⟩,⟨44,24,1⟩,⟨44,30,1⟩,⟨45,15,12⟩,⟨45,22,1⟩,
  ⟨45,26,1⟩]

def label (i : V) : Slot := ⟨i.val+1, by omega⟩
def embed (i : V) : State := ⟨i.val+1, by omega⟩

def charge : V → ℤ := ![12,12,-12,12,-12,12,-12,12,12,-12,-12,-12,9,-9,-9,9,48,9,27,27,9,-27,-9,-9,-27,-48,9,-9,-9,9,-48,48,-48,48,-12,-12,12,-12,-12,12,12,12,-12,12,-12,12]
def mass8 : V → ℤ := ![8,8,8,8,8,8,8,8,8,8,8,8,9,9,9,9,16,9,9,9,9,9,9,9,9,16,9,9,9,9,16,16,16,16,8,8,8,8,8,8,8,8,8,8,8,8]
def value3 : V → ℤ := ![-3,-3,3,-3,3,-3,3,-3,-3,3,3,3,-2,2,2,-2,-6,-2,-6,-6,-2,6,2,2,6,6,-2,2,2,-2,6,-6,6,-6,3,3,-3,3,3,-3,-3,-3,3,-3,3,-3]

def parent : V → V := ![0,16,15,15,17,17,24,19,19,13,13,23,9,0,2,0,0,0,3,0,10,10,2,9,9,6,3,4,10,5,9,3,10,5,21,24,13,13,21,12,17,15,13,20,24,15]
def positive (L : List Link) : Prop := ∀ a ∈ L, 0 < a.f

def incident (e : Link) (i : V) : ℤ :=
    (if e.s = i then e.f else 0) - (if e.t = i then e.f else 0)

def net (L : List Link) (i : V) : ℤ := (L.map fun e => incident e i).sum

def touches (e : Link) (i j : V) : Prop :=
    (e.s = i ∧ e.t = j) ∨ (e.s = j ∧ e.t = i)

set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

theorem cover : ∀ a ∈ base, coeff (embed a.s) (embed a.t) ≠ 0 ∧
    (label a.s,label a.t) ∈ typeEdges := by decide +kernel

theorem valid : positive base := by unfold positive; decide +kernel

theorem normalize : ∀ i, 2*charge i = -mass8 i * value3 i := by decide +kernel

theorem exactNet : ∀ i, net base i = charge i := by decide +kernel

theorem first : ∀ i, i = 0 ∨ ∃ e ∈ base, touches e i (parent i) := by
  unfold touches
  decide +kernel

theorem up : ∀ i, parent (parent (parent (parent (parent i)))) = 0 := by decide +kernel

theorem connected (x : V → ℤ) (h : ∀ e ∈ base, x e.s = x e.t) : ∀ i, x i = x 0 := by
  have u (i : V) : x i = x (parent i) := by
    rcases first i with hi | ⟨e,he,ha⟩
    · subst i; rfl
    rcases ha with ⟨hs,ht⟩ | ⟨ht,hs⟩
    · rw [← hs]; exact (h e he).trans (congrArg x (by rw [ht,hs]))
    · rw [← hs]; exact (h e he).symm.trans (congrArg x (by rw [ht,hs]))
  intro i
  calc
    _ = x (parent (parent (parent (parent (parent i)))) ) :=
        (u i).trans ((u _).trans ((u _).trans ((u _).trans (u _))))
    _ = _ := by rw [up]

end RootShell
