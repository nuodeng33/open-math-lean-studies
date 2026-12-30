import Mathlib.Data.Nat.Basic

namespace StableFill

def Decreases (L : ℕ → ℕ → Prop) := ∀ {a b r}, a ≤ b → L b r → L a r
def Reaches (L : ℕ → ℕ → Prop) := ∀ n, ∃ M, ∀ r, M ≤ r → L n r
def Permanent (L : ℕ → ℕ → Prop) (r : ℕ) := ∀ n, L n r
def Often (f : ℕ → Prop) := ∀ M, ∃ r, M ≤ r ∧ f r
variable {L : ℕ → ℕ → Prop}

theorem stop_small (h : Decreases L) (m : ℕ) :
    ∃ n, ∀ r, r<m → L n r → Permanent L r := by
  induction m with
  | zero => exact ⟨0,fun r hr => (Nat.not_lt_zero r hr).elim⟩
  | succ m ih =>
    obtain ⟨n,hn⟩ := ih
    by_cases hx : Permanent L m
    · refine ⟨n,fun r hr hl => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl|hr'
      · exact hx
      · exact hn _ hr' hl
    unfold Permanent at hx
    obtain ⟨b,hb⟩ := not_forall.mp hx
    refine ⟨max n b,fun r hr hl => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hr) with rfl|hr'
    · exact (hb (h (le_max_right _ _) hl)).elim
    · exact hn _ hr' (h (le_max_left _ _) hl)

theorem split (h : Decreases L) (ht : Reaches L) (f : ℕ → Prop) :
    (∀ n, ∃ r, L n r ∧ f r) ↔ (∃ r, Permanent L r ∧ f r) ∨ Often f := by
  constructor
  · intro ha
    by_cases hb : ∃ r, Permanent L r ∧ f r
    · exact Or.inl hb
    right
    intro m
    obtain ⟨n,hn⟩ := stop_small (L:=L) h m
    obtain ⟨r,hr,hf⟩ := ha n
    exact ⟨r,le_of_not_gt (fun hlt => hb ⟨r,hn r hlt hr,hf⟩),hf⟩
  · rintro (⟨r,hp,hf⟩|ho) n
    · exact ⟨r,hp n,hf⟩
    · obtain ⟨m,hm⟩ := ht n
      obtain ⟨r,hr,hf⟩ := ho m
      exact ⟨r,hm r hr,hf⟩

end StableFill
