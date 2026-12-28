module

public import LogRank.ThresholdProfiles

/-! Simultaneous rounding in every barycentric coordinate.
A short profile gives entrywise closeness within each class. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Charts

open Finset Matrix Saddle
variable {X Y Z I J : Type} {r n m k d : ℕ} {F : Matrix X Y ℝ} {a : X → Vec r}

open Paths
variable {t : ℝ}

open Profile

def count (r k : ℕ) := r * (2*k+1)

def thresholds (r k : ℕ) : Fin (count r k) ≃ Fin r × Fin (2*k+1) :=
  Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,count])

def index (r k : ℕ) (i) := ((thresholds r k) i).1
def cut (r k : ℕ) (i : Fin (count r k)) : ℝ := (((thresholds r k) i).2.val:ℝ) / k - 1

theorem grid_exists {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1)
    (hk : 0 < k) (hh : a + 3/k < b) :
    ∃ j : Fin (2*k+1), a ≤ j.val/(k:ℝ)-1-1/k ∧ j.val/(k:ℝ)-1+1/k ≤ b := by
  have hp : (0:ℝ) < k := by positivity
  have hq : 0 ≤ (a+1)*k+2 := by nlinarith [(abs_le.mp ha).1]
  let j := ⌊(a+1)*k+2⌋₊
  have hu : (j:ℝ) ≤ (a+1)*k+2 := Nat.floor_le hq
  have hl : (a+1)*k+2 < (j:ℝ)+1 := Nat.lt_floor_add_one _
  field_simp at hh
  have he : (j:ℝ) ≤ 2*k := by nlinarith [(abs_le.mp hb).2]
  refine ⟨⟨j,Nat.lt_succ_of_le (by exact_mod_cast he)⟩,?_,?_⟩
  · dsimp
    field_simp
    linarith
  dsimp
  field_simp
  linarith

theorem grid_close (ha : ∀ x, unit (a x)) (hk : 0 < k) {x y : X}
    (hh : Compatible (ask a (index r k) (cut r k) (1/k)) x y)
    (j : Fin r) : |a x j - a y j| ≤ 3/k := by
  have hu (l : Fin (2*k+1)) : let c := (l.val:ℝ)/k-1
      ¬(a x j ≤ c-1/k ∧ c+1/k ≤ a y j) ∧ ¬(a y j ≤ c-1/k ∧ c+1/k ≤ a x j) := by
    obtain ⟨i,hi⟩ := (thresholds r k).surjective (j,l)
    have he := hh i
    simp only [ask,index,cut,hi] at he
    exact ⟨fun h => Bool.false_ne_true (he false true h.1 h.2),
      fun h => Bool.false_ne_true (he true false h.2 h.1).symm⟩
  rw [abs_le]
  constructor
  · by_contra! hv
    obtain ⟨l,hl⟩ := grid_exists (ha x j) (ha y j) hk (by linarith)
    exact (hu l).1 hl
  by_contra! hv
  obtain ⟨l,hl⟩ := grid_exists (ha y j) (ha x j) hk (by linarith)
  exact (hu l).2 hl

def bits (r k : ℕ) := height (count r k+1)*(height (count r k+1)*(2*k^2)+1)

theorem encode [Fintype X] (hb : Bounded a) (ha : ∀ x, unit (a x)) (hk : 0 < k) :
    ∃ c : X → Fin (2^bits r k), ∀ x y, c x = c y → ∀ j, |a x j - a y j| ≤ 3/k := by
  obtain ⟨c,hc⟩ := threshold_code hb (index r k) (cut r k) hk univ
  let l := count r k
  let d := height (l+1)*(2*k^2)+1
  have hs : Fintype.card (Code l d) ≤ Fintype.card (Fin (2^bits r k)) := by
    rw [code_size,Fintype.card_fin,bits,pow_mul]
    exact Nat.pow_le_pow_left (lt_two_height _).le _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hs
  exact ⟨e ∘ c,fun x y he => grid_close ha hk
    (hc x (mem_univ _) y (mem_univ _) (e.injective he))⟩

end LogRank.Charts
