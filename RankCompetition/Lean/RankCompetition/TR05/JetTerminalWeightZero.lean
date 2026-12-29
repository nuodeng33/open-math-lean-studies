module

public import RankCompetition.TR05.JetTerminalWeightBlocks

/-!
At zero the reversed blocks appear cumulatively. Subtract the preceding block
with a delayed shift to recover each individual column of the input frame.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter
open scoped Topology Classical

namespace RankCompetition.TR05.Jet.Terminal.Weight

variable {N u r k L : ℕ}

/-- Read the coefficients ending at p backwards, stopping before n. -/
def reversePart (n p : ℕ) (g : ℕ → Fin k → ℝ) (m : ℕ) : Fin k → ℝ :=
  if m + n ≤ p then g (p-m) else 0

def initial (n : ℕ) (p : Fin r → ℕ) (g : ℕ → Fin k → ℝ) :
    Option (Fin r) → ℕ → Fin k → ℝ
  | none => fun m => if m < n then g m else 0
  | some a => reversePart n (p a) g

def shifted (b : Fin L → ℕ) (v : ℕ → Fin k → ℝ) (s : ℕ) (i : Fin k × Fin L) : ℝ :=
  if s ≤ b i.2 then v (b i.2-s) i.1 else 0

namespace Layout

variable (P : Layout N r) (W : Option (Fin r) → ℕ → Fin k → ℝ)
  (e : Fin k → ℝ) (b : Fin L → ℕ) (hw : ∀ a m, P.len a ≤ m → W a m = 0)

include hw in
theorem initial_first :
    initial (P.len none) P.last (P.pack W e) none = W none := by
  funext m
  simp only [initial]
  by_cases h : m < P.len none
  · rw [ite_eq_left h, P.pack_first W e h]
  · rw [ite_eq_right h, hw none m (by omega)]

include hw in
theorem shifted_reverse (a : Fin r) (s : ℕ) :
    shifted b (initial (P.len none) P.last (P.pack W e) (some a)) s =
      shifted b (W (some a)) s +
        shifted b (reversePart (P.len none) (P.start a.val-1) (P.pack W e))
          (s + P.len (some a)) := by
  have ha := P.block a
  have hp := P.pos none
  funext i
  simp only [Pi.add_apply, shifted, initial, reversePart]
  by_cases hs : s ≤ b i.2
  · rw [ite_eq_left hs, ite_eq_left hs]
    by_cases h : b i.2 - s < P.len (some a)
    · rw [ite_eq_left (by omega), P.pack_reverse W e a h, ite_eq_right (by omega), add_zero]
    · rw [hw _ _ (le_of_not_gt h), Pi.zero_apply, zero_add,
        ite_eq_left (show s + P.len (some a) ≤ b i.2 from by omega)]
      have he : P.last a - (b i.2 - s) =
          P.start a.val - 1 - (b i.2 - (s + P.len (some a))) := by omega
      split_ifs <;> first | rfl | omega | rw [he]
  · rw [ite_eq_right hs, ite_eq_right hs, ite_eq_right (by omega), add_zero]

end Layout

variable (P : Layout N (u-1)) (W : Option (Fin (u-1)) → ℕ → Fin k → ℝ)
  (e : Fin k → ℝ) (b : Fin L → ℕ)

/-- The coefficient family surviving the weight specialization. -/
def leading : Index N u → Fin k × Fin L → ℝ :=
  frame (N:=N) (u:=u) (initial (P.len none) P.last (P.pack W e))
    (P.pack W e (N-1)) b

theorem previous_mem (hb : ∀ i, b i < N) (a : Fin (u-1)) (s : ℕ) :
    shifted b (reversePart (P.len none) (P.start a.val-1) (P.pack W e)) s ∈
      Submodule.span ℝ (Set.range (leading P W e b)) := by
  by_cases hs : s < N
  · by_cases ha : a.val = 0
    · have hn := P.pos none
      have he : reversePart (P.len none) (P.start a.val-1) (P.pack W e) = 0 := by
        funext m
        rw [ha, P.start_zero, reversePart, ite_eq_right (by omega)]
        rfl
      rw [he, show shifted b (0 : ℕ → Fin k → ℝ) s = 0 from by
        funext i; simp [shifted]]
      exact Submodule.zero_mem _
    · let c : Fin (u-1) := ⟨a.val-1, by omega⟩
      have he : P.start a.val-1 = P.last c := by
        rw [Layout.last, show c.val+1 = a.val from Nat.sub_add_cancel (by omega)]
      rw [he]
      exact Submodule.subset_span ⟨some (some c, ⟨s,hs⟩), rfl⟩
  · have he (v : ℕ → Fin k → ℝ) : shifted b v s = 0 := by
      funext i
      have := hb i.2
      rw [shifted, ite_eq_right (by omega)]
      rfl
    rw [he]
    exact Submodule.zero_mem _

theorem leading_independent (hw : ∀ a m, P.len a ≤ m → W a m = 0)
    (hb : ∀ i, b i < N) (hi : LinearIndependent ℝ (frame (N:=N) (u:=u) W e b)) :
    LinearIndependent ℝ (leading P W e b) := by
  have hspan : Submodule.span ℝ (Set.range (frame (N:=N) (u:=u) W e b)) ≤
      Submodule.span ℝ (Set.range (leading P W e b)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_ | ⟨_ | a, s⟩, rfl⟩
    · refine Submodule.subset_span ⟨none, ?_⟩
      rw [leading, P.pack_extra]
      rfl
    · refine Submodule.subset_span ⟨some (none,s), ?_⟩
      funext i
      simp only [leading, frame, P.initial_first W e hw]
    · change shifted b (W (some a)) s.val ∈ _
      rw [eq_sub_of_add_eq (P.shifted_reverse W e b hw a s.val).symm]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨some (some a,s), rfl⟩)
        (previous_mem P W e b hb a _)
  rw [linearIndependent_iff_card_eq_finrank_span] at hi ⊢
  exact (hi.le.trans (Submodule.finrank_mono hspan)).antisymm (finrank_range_le_card _)

end RankCompetition.TR05.Jet.Terminal.Weight
