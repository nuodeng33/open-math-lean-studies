module

public import LogRank.AbundantLive

/-! Splitting all large classes lowers the maximum uncut multiplicity along every surviving path. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

def tag (f : X → Y → Bool) (U : Finset X) (y : Y) := U.filter fun i => f i y = true

@[simp] theorem tag_mem {U : Finset X} {x : X} {y : Y} :
    x ∈ tag f U y ↔ x ∈ U ∧ f x y = true := by simp [tag]

theorem same {U : Finset X} {i : X} {y z : Y} (he : tag f U y = tag f U z)
    (hi : i ∈ U) : f i y = f i z := by
  apply Bool.eq_iff_iff.mpr
  have hh : i ∈ tag f U y ↔ i ∈ tag f U z := by rw [he]
  simpa only [tag_mem,hi,true_and] using hh

variable [Fintype Y] {U : Finset X} {x : X}

def group (f : X → Y → Bool) (U : Finset X) (y : Y) := fiber (tag f U) (tag f U y)

theorem refinement (f : X → Y → Bool) (U : Finset X) (x : X) (y : Y) :
    group f (insert x U) y ⊆ (group f U y).filter (fun z => f x z = f x y) := by
  intro z hz
  have ht : tag f (insert x U) z = tag f (insert x U) y := (mem_filter.mp hz).2
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,same ht (mem_insert_self ..)⟩
  ext i
  by_cases hi : i ∈ U
  · simp only [tag_mem,same ht (mem_insert_of_mem hi)]
  simp [hi]

def Narrow (f : X → Y → Bool) (U : Finset X) (N t n : ℕ) :=
  ∀ y : Y, N*(group f U y).card ≤ Fintype.card Y ∨
    t^n*(group f U y).card ≤ (t-1)^n*Fintype.card Y

theorem Narrow.step (h : Narrow f U N t n) (hx : Splits f N t (tag f U) x) :
    Narrow f (insert x U) N t (n+1) := by
  intro y
  let V := group f U y
  have ha := card_le_card (refinement f U x y)
  have hb := ha.trans (card_filter_le _ _)
  by_cases hu : N*V.card ≤ Fintype.card Y
  · exact Or.inl ((Nat.mul_le_mul_left _ hb).trans hu)
  have hc := (h y).resolve_left hu
  have hh : V.card ≤ t*missed f V (f x y) x := hx y (le_of_not_ge hu) _
  have he : (V.filter fun z => f x z = f x y).card + missed f V (f x y) x = V.card :=
    card_filter_add_card_filter_not _
  have hp : t*(group f (insert x U) y).card ≤ (t-1)*V.card := by
    have hj := Nat.mul_le_mul_left t ha
    have hm := Nat.mul_le_mul_left t he.le
    rw [mul_add] at hm
    rw [Nat.sub_mul,one_mul]
    unfold V at *
    omega
  right
  rw [pow_succ,pow_succ',mul_assoc,mul_assoc]
  apply (Nat.mul_le_mul_left _ hp).trans
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ hc

end LogRank.Abundant
