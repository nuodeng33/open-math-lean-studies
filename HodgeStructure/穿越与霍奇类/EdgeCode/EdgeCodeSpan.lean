import EdgeCodeGenerate

namespace EdgeCode

variable {V : Type*} [Fintype V] {C : Submodule Bit (V → Bit)} {k : ℕ}

theorem unit_word : Build C k 0 := by
  have he : parity (0 : V → ℕ) = 0 := by ext; simp [parity]
  exact .start _ (he.symm ▸ C.zero_mem) (by simp [cost])

theorem from_span {x : V → Bit} (h : x ∈ available C k) :
    ∃ c, Build C k c ∧ parity c = x := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    have hm : y ∈ C ∧ cost (lift y) ≤ k := hy
    exact ⟨lift y, .start _ (by rw [parity_lift]; exact hm.1) hm.2, parity_lift _⟩
  | zero => exact ⟨0, unit_word, by ext; simp [parity]⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨c, hc, rfl⟩ := h1
    obtain ⟨d, hd, rfl⟩ := h2
    exact ⟨c+d, .combine hc hd, parity_sum _ _⟩
  | smul a x _ ih =>
    rcases two_cases a with rfl | rfl
    · rw [zero_smul]
      exact ⟨0, unit_word, by ext; simp [parity]⟩
    · simpa using ih

theorem same_class {c d : V → ℕ} (hc : Build C k c) (h : parity c = parity d) :
    Build C k d := by
  have hsum := hc.insert (fun i => d i / 2)
  rw [half_counts h] at hsum
  exact Build.erase _ hsum

theorem criterion (c : V → ℕ) :
    Build C k c ↔ parity c ∈ available C k := by
  refine ⟨forward, fun h => ?_⟩
  obtain ⟨d,hd,hp⟩ := from_span h
  exact same_class hd hp

end EdgeCode
