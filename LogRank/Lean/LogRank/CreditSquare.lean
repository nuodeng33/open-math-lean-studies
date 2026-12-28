module

public import LogRank.RetainColumns
public import LogRank.GridCriterion

/-! An actual monochromatic square from a common signal dictionary.
It may be defined only on a sublist of the columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


variable {m k n d : ℕ} {A : Finset X} {B : Finset Y}
  {f : X → Y → Bool} {w : Bool} {c : Y → X → ℝ}

omit [Fintype X] [Fintype Y] in
theorem rectangle (hm : 0 < m) (hk : 2*k ≤ m) (hb : 2*m ≤ B.card)
    (hh : ∀ x ∈ A, (B.filter fun y => f x y ≠ w).card ≤ k)
    (ha : 16^k * m ≤ A.card) : Grid.HasSquare f m := by
  obtain ⟨U,_,V,_,hu,hv,he⟩ := iterate (n := m) hm hk (by omega : m + m ≤ B.card) hh
  have hx : (m:ℝ) ≤ U.card := by
    have hu' : 0 ≤ 1 - (k:ℝ)/m := by
      rw [sub_nonneg,div_le_iff₀ (by exact_mod_cast hm : (0:ℝ)<m),one_mul]
      exact_mod_cast (by omega : k ≤ m)
    calc
      _ ≤ ((1 - (k:ℝ)/m)^m * 16^k)*m :=
        le_mul_of_one_le_left (by positivity) (slight_loss hm hk)
      _ = _ := mul_assoc _ _ _
      _ ≤ _ := (mul_le_mul_of_nonneg_left (show 16^k*(m:ℝ) ≤ A.card by exact_mod_cast ha)
        (pow_nonneg hu' _)).trans hu
  have hj : Fintype.card (Fin m) ≤ Fintype.card ↥U := by
    rw [Fintype.card_fin,Fintype.card_coe]; exact_mod_cast hx
  have hl : Fintype.card (Fin m) ≤ Fintype.card ↥V := by
    rw [Fintype.card_fin,Fintype.card_coe,hv]
  obtain ⟨l⟩ := Function.Embedding.nonempty_of_card_le hj
  obtain ⟨r⟩ := Function.Embedding.nonempty_of_card_le hl
  exact ⟨w,l.trans ⟨Subtype.val,Subtype.val_injective⟩,r.trans
    ⟨Subtype.val,Subtype.val_injective⟩,fun i j => he _ (l i).property _ (r j).property⟩

def cuts (f : X → Y → Bool) := fun y x => Paths.signed f x y

omit [Fintype X] in
theorem majority (g : Y → Bool) (hy : 4*m ≤ Fintype.card Y) :
    ∃ w, 2*m ≤ (univ.filter fun y => g y = w).card := by
  have hh := card_filter_add_card_filter_not (s := univ) (fun y => g y = true)
  simp only [card_univ,Bool.not_eq_true] at hh
  by_cases h : 2*m ≤ (univ.filter fun y => g y = true).card
  · exact ⟨true,h⟩
  exact ⟨false,by omega⟩

theorem close_error {x i : X} (hi : i ∈ close (cuts f) k x) (w : Bool) :
    ((univ.filter fun y => f x y = w).filter fun y => f i y ≠ w).card ≤ k := by
  apply le_trans _ (mem_filter.mp hi).2
  apply card_le_card
  intro y hy
  obtain ⟨hy',hne⟩ := mem_filter.mp hy
  have hw := (mem_filter.mp hy').2
  apply mem_filter.mpr
  refine ⟨mem_univ _,?_⟩
  simp only [cuts,Paths.signed,Matrix.of_apply,hw]
  cases w <;> cases he : f i y <;> first | solve | norm_num | grind

theorem local_square [Nonempty X] (hm : 0 < m) (hk : 2*k ≤ m)
    (hy : 4*m ≤ Fintype.card Y) (ht : 0 ≤ t) (hd : affordable z (n*t) d)
    (hc : ∀ y x, Separates (kernel t z) x (cuts f y) (c y x))
    (he : within (cuts f) c n k)
    (hx : 8 * (Fintype.card Z+1)^d * (16^k*m) ≤ Fintype.card X) : Grid.HasSquare f m := by
  have hs : decides (cuts f) := by
    intro y x
    cases h : f x y <;> norm_num [cuts,Paths.signed,h]
  obtain ⟨x,hh⟩ := cluster ht hd hs hc he
  have hu := Nat.le_of_mul_le_mul_left (hx.trans hh) (by positivity)
  obtain ⟨w,hw⟩ := majority (f x) hy
  exact rectangle hm hk hw (fun _ h => close_error h w) hu

end LogRank.Angle
