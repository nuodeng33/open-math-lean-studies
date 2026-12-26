module

public import TensorFrontiers.TR10.Cubic.Graph.Adj
public import TensorFrontiers.TR10.Cubic.Normalize.Euler

/-! Counting the directed entries on a vertex star. -/

@[expose] public section
set_option autoImplicit false
open Finset
open TensorFrontiers.TR10.Cubic.Normalize

namespace TensorFrontiers.TR10.Cubic.Graph

variable {n m : ℕ} [NeZero n]
  {F : Fin m → Fin 4 → Fin n} {inc : Fin n → List (Fin m)}
  {adj : Fin n → ℕ} {p : Fin m → Fin n → ℂ}
  {S : Finset (Fin m)} {N : Finset (Fin n)} {i : Fin n}

/-- A protected vertex has at most 18 vertices in its closed neighborhood.
The separate equality in listedOK checks this bound in each application. -/
def vertices (n : ℕ) [NeZero n] (x : ℕ) : List (Fin n) := listing n 18 x

def listedOK (n : ℕ) [NeZero n] (x : ℕ) : Bool :=
  combine bit (vertices n x) == x

theorem vertices_nodup (n : ℕ) [NeZero n] (x : ℕ) :
    (vertices n x).Nodup := listing_nodup _ _ _

theorem listedOK_spec {x : ℕ} (h : listedOK n x = true) {j : Fin n} :
    j ∈ vertices n x ↔ has x j := by
  have hh : combine bit (vertices n x) = x := beq_iff_eq.mp h
  rw [← mem_combine_bits, hh]

theorem vertices_spec
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (ha : ∀ i, adjCheck F inc adj i = true)
    (hn : ∀ j, j ∈ N ↔ shares p i j)
    (hl : listedOK n (adj i) = true) : (vertices n (adj i)).toFinset = N := by
  ext j
  rw [List.mem_toFinset, listedOK_spec hl, hn, shares_iff hp hinc ha]
  rfl

def rowCheck (F : Fin m → Fin 4 → Fin n) (inc : Fin n → List (Fin m))
    (adj : Fin n → ℕ) (i : Fin n) : Bool :=
  let vs := vertices n (adj i)
  let row := pairMask F inc i
  vs.all (fun j => listedOK n (row j)) &&
    decide ((inc i).length + 6 ≤ 2 * vs.length) &&
    decide ((vs.map (fun j => (vertices n (row j)).length)).sum + 8 ≤
      2 * (inc i).length + 5 * vs.length)

theorem row_spec
    (hp : ∀ t i, p t i ≠ 0 ↔ ∃ j, F t j = i)
    (hinc : ∀ i t, t ∈ inc i ↔ p t i ≠ 0)
    (hnod : ∀ i, (inc i).Nodup)
    (ha : ∀ i, adjCheck F inc adj i = true)
    (hs : ∀ t, t ∈ S ↔ p t i ≠ 0)
    (hn : ∀ j, j ∈ N ↔ shares p i j)
    (hl : listedOK n (adj i) = true)
    (hc : rowCheck F inc adj i = true) :
    S.card + 6 ≤ 2 * N.card ∧ entryCount p S N + 8 ≤ 2 * S.card + 5 * N.card := by
  classical
  simp only [rowCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
  have hS : S = (inc i).toFinset := by
    ext t
    rw [hs, List.mem_toFinset, hinc]
  have hN := vertices_spec hp hinc ha hn hl
  have hs' : S.card = (inc i).length := hS ▸ List.toFinset_card_of_nodup (hnod i)
  have hn' : N.card = (vertices n (adj i)).length := by
    rw [← hN, List.toFinset_card_of_nodup (vertices_nodup _ _)]
  have hj (j : Fin n) (hj : j ∈ N) :
      N.filter (pairedOn p S j) = (vertices n (pairMask F inc i j)).toFinset := by
    have hx : j ∈ (vertices n (adj i)).toFinset := hN.symm ▸ hj
    have hr := hc.1.1 j (List.mem_toFinset.mp hx)
    ext k
    rw [mem_filter, List.mem_toFinset, listedOK_spec hr, ← paired_iff hp hinc hs]
    refine ⟨fun h => h.2, fun h => ⟨?_,h⟩⟩
    obtain ⟨t,ht,_,hk⟩ := h
    exact (hn k).mpr ⟨t,(hs t).mp ht,hk⟩
  have he : entryCount p S N =
      ((vertices n (adj i)).map (fun j => (vertices n (pairMask F inc i j)).length)).sum := by
    unfold entryCount
    rw [← List.sum_toFinset _ (vertices_nodup n (adj i)), hN]
    exact sum_congr rfl fun j h => (congrArg Finset.card (hj j h)).trans
      (List.toFinset_card_of_nodup (vertices_nodup _ _))
  rw [he, hs', hn']
  exact ⟨hc.1.2, hc.2⟩

end TensorFrontiers.TR10.Cubic.Graph
