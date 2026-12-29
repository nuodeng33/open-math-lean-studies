module

public import RankCompetition.TR05.JetTerminalNetLast

/-!
A cyclic packet with G consecutive primary receivers. Reversing the positions
in this interval gives the required receiver reciprocity.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Window

variable {A B C r G H M R p u : ℕ}

open Circuit.EqualRows

variable (ha : 3 ≤ A)

def walk (i : Fin A) : ℕ → Fin A
  | 0 => i
  | d+1 => Duo.turn ha (walk i d)

theorem walk_cases (i : Fin A) {d : ℕ} (hd : d < A) :
    (walk ha i d).val = i.val+d ∨ (walk ha i d).val+A = i.val+d := by
  induction d with
  | zero => left; rfl
  | succ d ih =>
    have h := ih (by omega)
    have ht : (Duo.turn ha (walk ha i d)).val = (walk ha i d).val+1 ∨
        (Duo.turn ha (walk ha i d)).val+A = (walk ha i d).val+1 := rotate_cases _ _
    rw [walk]
    omega

variable (hg : G+1 < A) (n : Fin A → ℕ)

def packet : Net (Fin A) where
  n := n
  F i := (range G).image (fun d => walk ha i (d+1))
  f := rotation A (G+1) hg

theorem last (i : Fin A) : (packet ha hg n).f i = walk ha i (G+1) := by
  have := walk_cases ha i hg
  have := rotate_cases hg i
  apply Fin.ext
  change (rotation A (G+1) hg i).val = _
  omega

include hg in
theorem inject (i : Fin A) : Set.InjOn (fun d => walk ha i (d+1)) (range G : Finset ℕ) := by
  intro d hd e he h
  have hd' := mem_range.mp hd
  have he' := mem_range.mp he
  have h₁ := walk_cases ha i (by omega : d+1 < A)
  have h₂ := walk_cases ha i (by omega : e+1 < A)
  have h₃ : (walk ha i (d+1)).val = (walk ha i (e+1)).val := congrArg Fin.val h
  omega

theorem card (i : Fin A) : ((packet ha hg n).F i).card = G := by
  rw [packet, card_image_of_injOn (inject ha hg i), card_range]

theorem diff (i : Fin A) : (packet ha hg n).f i ≠ i := rotate_ne hg (by omega) i

theorem own (i : Fin A) : i ∉ (packet ha hg n).F i := by
  intro h
  obtain ⟨d,hd,he⟩ := mem_image.mp h
  have := mem_range.mp hd
  have hw := walk_cases ha i (by omega : d+1 < A)
  rw [he] at hw
  omega

theorem other (i : Fin A) : (packet ha hg n).f i ∉ (packet ha hg n).F i := by
  intro h
  obtain ⟨d,hd,he⟩ := mem_image.mp h
  have := mem_range.mp hd
  have hw := walk_cases ha i (by omega : d+1 < A)
  rw [he, last] at hw
  have := walk_cases ha i hg
  omega

theorem recv (i j : Fin A) :
    j ∈ (packet ha hg n).F i ↔ (packet ha hg n).f i ∈ (packet ha hg n).F j := by
  rw [last]
  have hl := walk_cases ha i hg
  constructor
  · intro h
    obtain ⟨d,hd,he⟩ := mem_image.mp h
    have hd' := mem_range.mp hd
    refine mem_image.mpr ⟨G-1-d, mem_range.mpr (by omega), ?_⟩
    have hw := walk_cases ha i (by omega : d+1 < A)
    rw [he] at hw
    have := walk_cases ha j (by omega : G-1-d+1 < A)
    apply Fin.ext
    omega
  · intro h
    obtain ⟨d,hd,he⟩ := mem_image.mp h
    have hd' := mem_range.mp hd
    refine mem_image.mpr ⟨G-1-d, mem_range.mpr (by omega), ?_⟩
    have hw := walk_cases ha j (by omega : d+1 < A)
    rw [he] at hw
    have := walk_cases ha i (by omega : G-1-d+1 < A)
    apply Fin.ext
    omega

theorem window_sum (i : Fin A) :
    n i + n ((packet ha hg n).f i) + ∑ j ∈ (packet ha hg n).F i, n j =
      ∑ d ∈ range (G+2), n (walk ha i d) := by
  rw [last]
  have h : (∑ j ∈ (packet ha hg n).F i, n j) =
      ∑ d ∈ range G, n (walk ha i (d+1)) := sum_image (inject ha hg i)
  rw [h, sum_range_succ, sum_range_succ' (fun d => n (walk ha i d)), walk]
  omega

end Window

end RankCompetition.TR05.Jet.Terminal
