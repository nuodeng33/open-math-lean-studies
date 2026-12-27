module

public import RankCompetition.NR01.TransferTenFastOutput
public import RankCompetition.NR01.TransferNineMovesData

/-! Certification obligations for a single support row.
The first layer contains the thirty singleton choices.
Subsequent layers are checked by parallel transitions.
Each possible terminal rank examines the corresponding
fields of the supplied candidate streams. -/

@[expose] public section
set_option autoImplicit false

namespace RankCompetition.NR01.Odd.Ten.Fast

def fields (p : ℕ) : ℕ :=
  ids.foldr (fun i w => ((Nine.tile p i ^^^ 511) ||| (w <<< 9))) 0

def singletons : Layer :=
  ⟨30,ids.foldr (fun i w => ((2^i) ||| (w <<< 32))) 0⟩

def rowWord (pieces : List ℕ) : ℕ :=
  pieces.foldr (fun a u => a ||| (u <<< 4096)) 0

def LayerOK (p : ℕ) (a : ℕ → Layer) (k : ℕ) :=
  ids.all (test (fields p) k (a k) (a (k+1))) = true

abbrev Out40 (p : ℕ) (a : ℕ → Layer) (k : ℕ) := forty p (fields p) (a k) k = true
abbrev Out42 (p : ℕ) (a : ℕ → Layer) (k : ℕ) := fortyTwo p (fields p) (a k) k = true

structure Verified (p : ℕ) (a : ℕ → Layer) : Prop where
  seed : a 1 = singletons
  step : ∀ k, 1 ≤ k → k ≤ 9 → LayerOK p a k
  small : ∀ k, 4 ≤ k → k ≤ 10 → Out40 p a k
  large : ∀ k, 5 ≤ k → k ≤ 9 → Out42 p a k

def Certified (p : ℕ) : Prop := ∃ a, Verified p a

abbrev chunkOK (p : ℕ) (a : ℕ → Layer) (k i n : ℕ) :=
  (List.range' i n).all (test (fields p) k (a k) (a (k+1))) = true

theorem join {p : ℕ} {a : ℕ → Layer} {k i n m : ℕ} (h : chunkOK p a k i n)
    (g : chunkOK p a k (i+n) m) : chunkOK p a k i (n+m) := by
  unfold chunkOK at *
  rw [← List.range'_append_1,List.all_append,Bool.and_eq_true]
  exact ⟨h,g⟩

theorem layer {p : ℕ} {a : ℕ → Layer} {k : ℕ}
    (h : chunkOK p a k 0 30) : LayerOK p a k := by
  unfold LayerOK ids
  rw [List.range_eq_range']
  exact h

theorem verify {p : ℕ} {a : ℕ → Layer} (seed : a 1 = singletons)
    (h₁ : LayerOK p a 1) (h₂ : LayerOK p a 2) (h₃ : LayerOK p a 3)
    (h₄ : LayerOK p a 4) (h₅ : LayerOK p a 5) (h₆ : LayerOK p a 6)
    (h₇ : LayerOK p a 7) (h₈ : LayerOK p a 8) (h₉ : LayerOK p a 9)
    (s₄ : Out40 p a 4) (s₅ : Out40 p a 5) (s₆ : Out40 p a 6)
    (s₇ : Out40 p a 7) (s₈ : Out40 p a 8) (s₉ : Out40 p a 9) (s₁₀ : Out40 p a 10)
    (b₅ : Out42 p a 5) (b₆ : Out42 p a 6) (b₇ : Out42 p a 7)
    (b₈ : Out42 p a 8) (b₉ : Out42 p a 9) : Certified p := by
  refine ⟨a,seed,?_,?_,?_⟩
  · intro k hk hu
    have h : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
    · exact h₈
    · exact h₉
  · intro k hk hu
    have h : k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact s₄
    · exact s₅
    · exact s₆
    · exact s₇
    · exact s₈
    · exact s₉
    · exact s₁₀
  intro k hk hu
  have h : k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact b₅
  · exact b₆
  · exact b₇
  · exact b₈
  · exact b₉

end RankCompetition.NR01.Odd.Ten.Fast
