module

public import RankCompetition.TR05.FanFace
public import RankCompetition.TR05.FanTile

/-!
Give every actor one terminal for each of its angular coordinates.
The marked actor has one additional terminal at a quadratic corner.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

abbrev Tips (I K : Type) := Option (I × K)
abbrev Keys (I K B : Type) := Words I (Tips I K) B

namespace Face
variable {p : Full n} (F : Face p S) (o : I)
  (a : Keys I (Coord p S) B → Cell n S)

def parent (o : I) : Tips I K → I
  | none => o
  | some u => u.1

def term : Tips I (Coord p S) → Cell n S
  | none => F.q
  | some (i,k) => star p (a (.inl i)) k

def guardSet : Tips I (Coord p S) → Finset S
  | none => F.both
  | some (_,k) => {k.1,F.alt k}

variable (ho : a (.inl o) = origin p S)
include ho

theorem guarded (i j : Tips I (Coord p S)) (hp : parent o j = parent o i)
    (hh : ∀ k ∈ F.guardSet i, F.term a j k = F.term a i k) : j = i := by
  rcases i with _|⟨i,k⟩ <;> rcases j with _|⟨j,l⟩
  · rfl
  · change j = o at hp
    subst j
    apply False.elim
    apply F.split_star l
    rw [← ho]
    exact (hh _ (F.alt_mem l)).symm
  · change o = i at hp
    subst i
    apply False.elim
    apply F.split_star k
    rw [← ho]
    exact hh _ (by simp [guardSet])
  change j = i at hp
  subst j
  rw [pinpoint (a := a (.inl i)) (i := k) (j := l) (hh _ (by simp [guardSet]))]

omit ho in
theorem top_close : Close F.q (origin p S) := by
  apply Close.low
  rw [F.top,card_pair F.diff]

def tile (ha : Code a) (ho : a (.inl o) = origin p S) : Tile a where
  code := ha
  owner := parent o
  tip := F.term a
  lock := F.guardSet
  size i := by
    rcases i with _|⟨i,k⟩
    · simp [guardSet,both,F.ne]
    simp [guardSet,(F.alt_ne k).symm]
  close i := by
    rcases i with _|⟨i,k⟩
    · simpa only [parent,ho,term] using F.top_close
    exact Close.near p _ k
  off i := by
    rcases i with _|⟨i,k⟩
    · change F.q ≠ a (.inl o)
      rw [ho]
      exact fun he => F.moved (k := F.e.1) (by simp [both]) (congrFun he _)
    exact star_diff p _ _
  unique := F.guarded o a ho

end Face

end RankCompetition.TR05.Fan
