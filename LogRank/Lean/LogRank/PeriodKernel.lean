module

public import LogRank.PeriodBlock
public import LogRank.ShiftRows

/-! A pair of opposite-color leaves forces the original column into a sum of two small kernels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {h c m L : ℕ} {f : X → Y → Bool} {A S T : Finset X} {B V : Finset Y}
variable {y z : Y} {b : Bool}

def Drop (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (d : ℕ) :=
  ∃ S ⊆ A, ∃ V ⊆ B, A.card ≤ 2^d * S.card ∧ B.card ≤ 2^d * V.card ∧
    16*size f S V ≤ 15*size f A B

def silent (f : X → Y → Bool) (B : Finset Y) (hs : S ⊆ A) : Angle.Functions A :=
  space f A B ⊓ (LinearMap.funLeft ℝ ℝ (inside hs)).ker

theorem silent_bill (f : X → Y → Bool) (B : Finset Y) (hs : S ⊆ A) :
    size f S B + finrank ℝ (silent f B hs) = size f A B :=
  rank_restrict_rows (grid f A B) (inside hs)

theorem silent_short (hn : ¬ Drop f A B L) (hs : S ⊆ A) (hm : A.card ≤ 2^L * S.card) :
    16 * finrank ℝ (silent f B hs) < size f A B := by
  have ht : 15*size f A B < 16*size f S B :=
    lt_of_not_ge fun he => hn ⟨S,hs,B,Subset.rfl,hm,Nat.le_mul_of_pos_left _
      (Nat.two_pow_pos _),he⟩
  have := silent_bill f B hs
  omega

theorem silent_contains (hs : S ⊆ A) (hy : y ∈ B) (hz : z ∈ B)
    (he : ∀ x ∈ S, (f x y ^^ f x z) = b) :
    contrast f A y z (!b) ∈ silent f B hs := by
  refine ⟨contrast_mem _ _ hy hz _,LinearMap.mem_ker.mpr ?_⟩
  funext x
  apply (contrast_zero f A y z (!b) (inside hs x)).mpr
  change (f x y ^^ f x z) ≠ (!b)
  rw [he _ x.property]
  cases b <;> decide

theorem double_member (U V : Angle.Functions A)
    (hp : contrast f A y z true ∈ U) (hq : contrast f A y z false ∈ V) :
    col f A y ∈ U ⊔ V := by
  have hh : col f A y = (1/2:ℝ) • (contrast f A y z true + contrast f A y z false) := by
    funext x
    simp only [contrast,↓reduceIte,Bool.false_eq_true,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,
      smul_eq_mul]
    ring
  rw [hh]
  exact Submodule.smul_mem _ _ (Submodule.add_mem _ (Submodule.mem_sup_left hp)
    (Submodule.mem_sup_right hq))

end LogRank.Periods
