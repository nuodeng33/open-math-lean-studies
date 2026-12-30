import SectorGrid
import Mathlib.Data.Fintype.EquivFin

namespace Sector

variable {n i j : ℕ}

theorem unit_mem (h : 0 < j) (g : j < p n) : j ∈ units n := by
  unfold p at g
  exact List.mem_map.mpr ⟨j-1,List.mem_range.mpr (by omega),by omega⟩

theorem unique (hn : n=8 ∨ n=9) (a : Fin n) (hi : i < p n) (hj : 0 < j)
    (gj : j < p n) (obs : ∀ k ∈ units n, row n i j k = row n 1 (label n a.val) k) :
    i=1 ∧ j=label n a.val := by
  have e : grid n a.val = true :=
    List.all_eq_true.mp (tables hn) a.val (List.mem_range.mpr a.isLt)
  have c : check n a.val i = true := List.all_eq_true.mp e i (List.mem_range.mpr hi)
  have h : cert n a.val i j = true := List.all_eq_true.mp c j (unit_mem hj gj)
  unfold cert at h
  rcases Bool.or_eq_true_iff.mp h with r | r
  · simpa using r
  · obtain ⟨k,u,v⟩ := List.any_eq_true.mp r
    simp [obs k u] at v

variable {U : Type} {S : U → Set (Fin n)} {phase : U → ℕ}

def compatible (S : U → Set (Fin n)) (phase : U → ℕ) : Prop :=
  ∀ u, ∀ a ∈ S u, ∃ i j, i < p n ∧ 0 < j ∧ j < p n ∧
  (∀ k ∈ units n, row n i j k = row n 1 (label n a.val) k) ∧
  (i=1 → phase u + j = p n)

theorem forced (hn : n=8 ∨ n=9) (h : compatible S phase)
    {u : U} {a : Fin n} (hu : a ∈ S u) : phase u = a.val+1 := by
  obtain ⟨i,j,hi,hj,gj,obs,b⟩ := h u a hu
  obtain ⟨rfl,rfl⟩ := unique hn a hi hj gj obs
  have t := b rfl
  unfold label p at t
  omega

theorem excludes (hn : n=8 ∨ n=9) (h : compatible S phase)
    {u : U} {a b : Fin n} (ha : a ∈ S u) (hb : b ∈ S u) : a=b := by
  exact Fin.ext (Nat.succ.inj ((forced hn h ha).symm.trans (forced hn h hb)))

theorem miss (hn : n=8 ∨ n=9) (h : compatible S phase) (hj : j<n)
    (f : Fin j → U) : ∃ a : Fin n, ∀ x, a ∉ S (f x) := by
  by_contra! ht
  choose g hg using ht
  have inj : Function.Injective g := by
    intro a b e
    exact excludes hn h ((congrArg (fun r => a ∈ S (f r)) e).mp (hg a)) (hg b)
  have w := Fintype.card_le_of_injective _ inj
  simpa using hj.not_ge (by simpa using w)

end Sector
