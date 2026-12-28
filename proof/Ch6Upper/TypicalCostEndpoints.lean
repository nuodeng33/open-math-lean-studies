module

public import MatrixCertificates.DegreeSixAlgebraic

/-! Generic finite-cost endpoint arithmetic for the actual relative-degree model
(`TYPICAL-COST.md` §1, Proposition 6.2, pp. 117–118). -/
@[expose] public section

namespace Ch6Upper.TypicalCost

open Set
open scoped Topology
noncomputable section
variable {X : Type*} [TopologicalSpace X]

def stratum (c : X → ℕ) (j : ℕ) : Set X := {x | c x = j}
def available (c : X → ℕ) (m : ℕ) : Set X := {x | c x ≤ m}
def typical (c : X → ℕ) : Set ℕ := {j | (interior (stratum c j)).Nonempty}
def regular (c : X → ℕ) : Set X := ⋃ j : ℕ, interior (stratum c j)

theorem regular_open (c : X → ℕ) : IsOpen (regular c) :=
  isOpen_iUnion fun _ => isOpen_interior

theorem typical_finite (c : X → ℕ) (N : ℕ) (bound : ∀ x, c x ≤ N) :
    (typical c).Finite := by
  apply (Set.finite_Iic N).subset
  intro j hj
  obtain ⟨x, hx⟩ := hj
  have he : c x = j := interior_subset hx
  exact he ▸ bound x

theorem typical_nonempty [Nonempty X] (c : X → ℕ) (hd : Dense (regular c)) :
    (typical c).Nonempty := by
  obtain ⟨x, _, hx⟩ := hd.inter_open_nonempty _ isOpen_univ
    (Set.univ_nonempty : (Set.univ : Set X).Nonempty)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
  exact ⟨j, x, hj⟩

theorem available_open_iff (c : X → ℕ) (hd : Dense (regular c)) (m : ℕ) :
    (interior (available c m)).Nonempty ↔ ∃ j ∈ typical c, j ≤ m := by
  constructor
  · intro h
    obtain ⟨x, hx, hr⟩ := hd.inter_open_nonempty _ isOpen_interior h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hr
    have he : c x = j := interior_subset hj
    have hl : c x ≤ m := interior_subset hx
    exact ⟨j, ⟨x, hj⟩, he ▸ hl⟩
  · rintro ⟨j, ⟨x, hx⟩, hjm⟩
    have hs : stratum c j ⊆ available c m := by
      intro y hy
      change c y = j at hy
      change c y ≤ m
      exact hy.symm ▸ hjm
    exact ⟨x, interior_mono hs hx⟩

theorem available_dense_iff (c : X → ℕ) (hd : Dense (regular c)) (m : ℕ) :
    Dense (available c m) ↔ ∀ j ∈ typical c, j ≤ m := by
  constructor
  · intro hh j hj
    obtain ⟨x, hx, ha⟩ := hh.inter_open_nonempty _ isOpen_interior hj
    have he : c x = j := interior_subset hx
    have hl : c x ≤ m := ha
    exact he ▸ hl
  · intro hh
    apply hd.mono
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    have he : c x = j := interior_subset hj
    change c x ≤ m
    exact he.symm ▸ hh j ⟨x, hj⟩

theorem dense_open_exact_iff (c : X → ℕ) (hd : Dense (regular c)) (m : ℕ) :
    Dense (available c m) ↔
      ∃ U : Set X, IsOpen U ∧ Dense U ∧ U ⊆ available c m := by
  constructor
  · intro h
    have hh := (available_dense_iff c hd m).mp h
    refine ⟨regular c, regular_open c, hd, ?_⟩
    intro x hx
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
    have he : c x = j := interior_subset hj
    change c x ≤ m
    exact he.symm ▸ hh j ⟨x, hj⟩
  · rintro ⟨U, _, hU, hsub⟩
    exact hU.mono hsub

theorem no_gap_iff_dense (c : X → ℕ) (m : ℕ) :
    ¬ ((closure (available c m))ᶜ).Nonempty ↔ Dense (available c m) := by
  rw [dense_iff_closure_eq]
  constructor
  · intro h
    apply Set.eq_univ_of_forall
    intro x
    by_contra hx
    exact h ⟨x, hx⟩
  · intro h
    rw [h]
    simp

/-- The two extrema of the true typical cost set are respectively the least
interior budget and least dense budget (`TYPICAL-COST.md` §1 Eq. (1)). -/
theorem typical_endpoints [Nonempty X] (c : X → ℕ) (N : ℕ)
    (bound : ∀ x, c x ≤ N) (hd : Dense (regular c)) :
    (typical c).Finite ∧ (typical c).Nonempty ∧
    ∃ a b : ℕ,
      IsLeast (typical c) a ∧
      IsLeast {m : ℕ | (interior (available c m)).Nonempty} a ∧
      IsGreatest (typical c) b ∧
      IsLeast {m : ℕ | ¬ ((closure (available c m))ᶜ).Nonempty} b ∧
      IsLeast {m : ℕ | ∃ U : Set X, IsOpen U ∧ Dense U ∧ U ⊆ available c m} b := by
  classical
  have hf := typical_finite c N bound
  have hn := typical_nonempty c hd
  let a := Nat.find hn
  let b := sSup (typical c)
  have ha : IsLeast (typical c) a :=
    ⟨Nat.find_spec hn, fun _ h => Nat.find_min' hn h⟩
  have hbdd : BddAbove (typical c) := ⟨N, fun j ⟨x, hx⟩ => (interior_subset hx : c x = j) ▸ bound x⟩
  have hb : IsGreatest (typical c) b := ⟨Nat.sSup_mem hn hbdd, fun _ h => le_csSup hbdd h⟩
  have hstart : (interior (available c a)).Nonempty :=
    (available_open_iff c hd a).mpr ⟨a, ha.1, le_rfl⟩
  have hend : Dense (available c b) :=
    (available_dense_iff c hd b).mpr fun _ hj => hb.2 hj
  refine ⟨hf, hn, a, b, ha, ⟨hstart, ?_⟩, hb, ⟨(no_gap_iff_dense c b).mpr hend, ?_⟩,
    ⟨(dense_open_exact_iff c hd b).mp hend, ?_⟩⟩
  · intro m hm
    obtain ⟨j, hj, hjm⟩ := (available_open_iff c hd m).mp hm
    exact (ha.2 hj).trans hjm
  · intro m hm
    exact (available_dense_iff c hd m).mp ((no_gap_iff_dense c m).mp hm) b hb.1
  · intro m hm
    exact (available_dense_iff c hd m).mp ((dense_open_exact_iff c hd m).mpr hm) b hb.1

end
end Ch6Upper.TypicalCost
