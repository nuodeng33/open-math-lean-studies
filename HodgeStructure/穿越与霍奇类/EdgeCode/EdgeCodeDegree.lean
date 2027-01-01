import EdgeCodeShift

namespace EdgeCode

variable {V : Type*} [Fintype V] {E : V → V → Prop} {v : V}

def target (E : V → V → Prop) (v : V) (d s : ℕ) (c : V → ℕ) : Prop :=
  Odd s ∧ d ≤ s ∧ boundary E v c s

def mixed (E : V → V → Prop) (v : V) (d a b u : ℕ) : Prop :=
  ∃ s c, target E v d s c ∧ s ≤ a ∧ cost c ≤ b ∧ fits (s + cost c) (a+b) u

def single (E : V → V → Prop) (v : V) (d m u : ℕ) : Prop :=
  ∃ s c, target E v d s c ∧ fits (s + cost c) m u

variable {d s a b u : ℕ} {c : V → ℕ}

omit [Fintype V] in
theorem ready (E : V → V → Prop) (v : V) (hs : Odd d) :
    target E v d d (fun _ => 1) :=
  ⟨hs, le_refl _, minimal_input E v hs⟩

theorem floor_slots (g : linked E v) (h : target E v d s c) :
    d ≤ s ∧ Fintype.card V ≤ cost c := ⟨h.2.1, floor_vertices g h.2.2 h.1⟩

theorem exact_first (g : linked E v) (h : target E v d s c)
    (ht : s + cost c ≤ d + Fintype.card V) :
    s = d ∧ c = (fun _ => 1) := by
  obtain ⟨hs, hc⟩ := floor_slots g h
  exact ⟨by omega, unique_counts g h.2.2 h.1 (by omega)⟩

theorem parity_ok (hd : Odd d) (hv : Odd (Fintype.card V)) :
    Even (d + Fintype.card V) := hd.add_odd hv

end EdgeCode
