import ParityLocal
import MAISO8.Length827Grid

/-! Connect the five integer grid channels to the actual training measure.
    Each off-diagonal (coin,price) tuple is counted exactly once. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Finset
abbrev Axis := Length827Grid.Field

def labelZ (i : Site) : ℤ := if p i < c i then 1 else -1
def H (i : Site) := Length827Grid.height (c i) (p i)
def cell (f : Axis) (i : Site) :=
  if 0 ≤ H i then Length827Grid.term f (c i) (labelZ i) (p i) else 0

def stratum {n : ℕ} (k : ℕ) : Finset (Datum n) := univ.filter (fun i => c i = k)

theorem stratum_iff {n k : ℕ} {i : Datum n} : i ∈ stratum k ↔ c i = k := by
  simp only [stratum,mem_filter,mem_univ,true_and]

attribute [local irreducible] stratum

theorem slice_sum {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ L) (l : List ℕ) (h : l.Nodup)
    (hvalid : ∀ x ∈ l, x ≤ L ∧ x ≠ k) (f : ℕ → ℤ) :
    ∑ i ∈ stratum (n:=L) k, (if p i ∈ l then f (p i) else 0) = (l.map f).sum := by
  rw [←List.sum_toFinset _ h,←sum_filter]
  apply sum_bij (fun i _ => p i)
  · exact fun _ hi => List.mem_toFinset.mpr (mem_filter.mp hi).2
  · intro i hi j hj hEq
    have hc := stratum_iff.mp (mem_filter.mp hi).1
    have hd := stratum_iff.mp (mem_filter.mp hj).1
    obtain ⟨hl,hn⟩ := hvalid _ (mem_filter.mp hi).2
    exact (encoding_bijective _ _ hl h1 h2 hn).unique ⟨rfl,hc⟩ ⟨hEq.symm,hd⟩
  · intro x hx
    have hl := List.mem_toFinset.mp hx
    obtain ⟨hm,hn⟩ := hvalid _ hl
    obtain ⟨i,hi,hc⟩ := (encoding_bijective _ _ hm h1 h2 hn).exists
    exact ⟨i,mem_filter.mpr ⟨stratum_iff.mpr hc, hi.symm ▸ hl⟩,hi⟩
  · exact fun _ _ => rfl

theorem row_bridge (f : Axis) {k : ℕ} (h1 : 1 ≤ k) (h2 : k ≤ L) :
    ∑ i ∈ stratum (n:=L) k, cell f i = Length827Grid.row f k := by
  have hp : ∀ x ∈ Length827Grid.positive k, x ≤ L ∧ x ≠ k := by
    intro x hx
    obtain ⟨h1,_,h3⟩ := (Length827Grid.positive_iff k x h2).mp hx
    exact ⟨h1,h3.ne⟩
  have hn : ∀ x ∈ Length827Grid.negative k, x ≤ L ∧ x ≠ k := by
    intro x hx
    obtain ⟨h1,_,h3⟩ := (Length827Grid.negative_iff k x).mp hx
    exact ⟨h1,h3.ne'⟩
  rw [Length827Grid.row,←slice_sum h1 h2 _ (by unfold Length827Grid.positive; simp [List.nodup_range']) hp,
    ←slice_sum h1 h2 _ (by unfold Length827Grid.negative; simp [List.nodup_range']) hn,←sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have hc := stratum_iff.mp hi
  have he := encoded i
  rw [cell,H,labelZ,hc]
  simp only [Length827Grid.positive_iff k (p i) h2, Length827Grid.negative_iff k (p i)]
  have hl : p i ≤ 827 := he.1
  have hk : p i ≠ k := hc ▸ he.2.2.2.1
  rcases lt_or_gt_of_ne hk with h|h <;> by_cases h0 : 0 ≤ Length827Grid.height k (p i) <;>
    simp [hl,h,h.not_gt,h0]

theorem grid_bridge (f : Axis) :
    ∑ i : Site, cell f i = Length827Grid.grid f := by
  have hc : ∀ i ∈ (univ : Finset Site), c i ∈ (List.range' 1 827).toFinset := by
    intro i _
    have h1 := (encoded i).2.1
    have h2 : c i ≤ 827 := (encoded i).2.2.1
    exact List.mem_toFinset.mpr ((Length827Grid.interval ..).mpr (by omega))
  rw [← sum_fiberwise_of_maps_to hc,Length827Grid.grid,←List.sum_toFinset _ (by simp [List.nodup_range'])]
  apply sum_congr rfl
  intro k hk
  obtain ⟨h1,h2⟩ := (Length827Grid.interval ..).mp (List.mem_toFinset.mp hk)
  have h := row_bridge f h1 (by unfold L;omega)
  unfold stratum at h
  exact h

end MAIS.CoinLine.Parity.Original
