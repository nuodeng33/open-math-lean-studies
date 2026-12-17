module

public import MAISO2Ordered

@[expose] public section

/-! Three shifted grids. A label is adequate whenever its grid is
uncertain, or when it is the genuine bin. Any two values compatible
with the same three labels are within one mesh, so no tie assumptions
on near-threshold behavior are needed. -/
open Set MeasureTheory Filter
open scoped BigOperators Classical ENNReal Topology
namespace MAIS.O2.Radius
noncomputable section
variable {G : Type} [Fintype G] [MeasurableSpace G] [MeasurableSingletonClass G]
    {K : G → Type} [∀ i, Fintype (K i)] {Q I : Type} [Fintype I]
variable {ζ : ℝ} {n : ℕ} {g : Payoff Q K}

variable {h a x y b : ℝ} {s t : Fin 3}

def bins (h : ℝ) : ℕ := ⌈2/h⌉₊+2
abbrev Bin (h : ℝ) := Fin (bins h)

instance binNonempty (h : ℝ) : Nonempty (Bin h) :=
  ⟨⟨0,by unfold bins;omega⟩⟩

def boundary (h : ℝ) (s : Fin 3) (j : ℕ) := -1+((j:ℝ)-1+s.val/3)*h

def far (h : ℝ) (x : ℝ) (s : Fin 3) :=
  ∀ j, h/8 ≤ |x-boundary h s j|

def labels (h x : ℝ) (s : Fin 3) (l : Bin h) :=
  far h x s → boundary h s l.val ≤ x ∧ x ≤ boundary h s (l.val+1)

theorem boundary_gap (hh : 0 < h) (hne : s ≠ t) (j k : ℕ) :
    h/3 ≤ |boundary h s j - boundary h t k| := by
  show _ ≤ _
  have hd : 3*j+s.val ≠ 3*k+t.val := by
    have : s.val ≠ t.val := fun e => hne (Fin.ext e)
    omega
  unfold boundary
  rcases lt_or_gt_of_ne hd with h1|h1
  · have he : (3:ℝ)*j+s.val+1 ≤ 3*k+t.val := by exact_mod_cast h1
    apply le_trans _ (neg_le_abs _)
    linarith [mul_le_mul_of_nonneg_right he hh.le]
  · have he : (3:ℝ)*k+t.val+1 ≤ 3*j+s.val := by exact_mod_cast h1
    apply le_trans _ (le_abs_self _)
    linarith [mul_le_mul_of_nonneg_right he hh.le]

theorem far_or_far (hh : 0 < h) (hne : s ≠ t) (x : ℝ) : far h x s ∨ far h x t := by
  by_contra! ha
  unfold far at ha
  push_neg at ha
  obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := ha
  have he := abs_sub_le (boundary h s j) x (boundary h t k)
  rw [abs_sub_comm _ x] at he
  linarith [boundary_gap hh hne j k]

theorem same_bin (hh : 0 < h) (u : Fin 3 → Bin h)
    (hx : ∀ s, labels h x s (u s)) (hy : ∀ s, labels h y s (u s)) :
    |x-y| ≤ h := by
  have ha (s : Fin 3) (hs : far h x s) (ht : far h y s) : |x-y| ≤ h := by
    obtain ⟨hl,hu⟩ := hx s hs
    obtain ⟨hl',hu'⟩ := hy s ht
    unfold boundary at hl hu hl' hu'
    push_cast at hu hu'
    rw [abs_le]
    constructor <;> linarith
  have two (s t : Fin 3) (hne : s ≠ t) (h1 : far h x s) (h2 : far h x t) : |x-y| ≤ h := by
    rcases far_or_far hh hne y with hy'|hy'
    · exact ha s h1 hy'
    · exact ha t h2 hy'
  by_cases h0 : far h x 0
  · rcases far_or_far hh (by decide : (1:Fin 3) ≠ 2) x with h1|h2
    · exact two 0 1 (by decide) h0 h1
    · exact two 0 2 (by decide) h0 h2
  · exact two 1 2 (by decide) ((far_or_far hh (by decide : (0:Fin 3) ≠ 1) x).resolve_left h0)
      ((far_or_far hh (by decide : (0:Fin 3) ≠ 2) x).resolve_left h0)

theorem actual_bin (hh : 0 < h) (hx : |x| ≤ 1) (s : Fin 3) :
    ∃ i : Bin h, boundary h s i.val ≤ x ∧ x ≤ boundary h s (i.val+1) := by
  let X := (x+1)/h+1-(s.val:ℝ)/3
  have hs : (s.val:ℝ) ≤ 2 := by exact_mod_cast (show s.val ≤ 2 by omega)
  have hX : 0 ≤ X := by unfold X;linarith [(div_nonneg
    (show 0 ≤ x+1 by linarith [(abs_le.mp hx).1]) hh.le)]
  have hY : X ≤ 2/h+1 := by
    unfold X
    linarith [div_le_div_of_nonneg_right (by linarith [(abs_le.mp hx).2] : x+1 ≤ 2) hh.le,
      Nat.cast_nonneg (α:=ℝ) s.val]
  have hk : ⌊X⌋₊ < bins h := by
    have h1 : ⌊X⌋₊ ≤ ⌈2/h⌉₊+1 := by
      have : (⌊X⌋₊:ℝ) ≤ (⌈2/h⌉₊:ℝ)+1 := by linarith [Nat.floor_le hX,Nat.le_ceil (2/h)]
      exact_mod_cast this
    unfold bins;omega
  refine ⟨⟨⌊X⌋₊,hk⟩,?_⟩
  have h1 := mul_le_mul_of_nonneg_right (Nat.floor_le hX) hh.le
  have h2 := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one X).le hh.le
  unfold X at h1 h2
  simp only [boundary,Nat.cast_add,Nat.cast_one]
  constructor <;> linarith [div_mul_cancel₀ (x+1) hh.ne']

#print axioms actual_bin
#print axioms same_bin

def compares (X : ℝ) (q : ℝ → Q) (π : Policy Q) (ζ b h : ℝ) :=
  ∀ t : ℝ, (h/8 ≤ X-t → 1/2+b/3 ≤ freqAt ζ π (q t)) ∧
    (h/8 ≤ t-X → 1/2+b/3 ≤ 1-freqAt ζ π (q t))

theorem boundary_mono (hh : 0 < h) (s : Fin 3) : Monotone (boundary h s) := by
  intro i j hij
  have h1 : (i:ℝ) ≤ j := by exact_mod_cast hij
  unfold boundary
  linarith [mul_le_mul_of_nonneg_right h1 hh.le]

theorem solid_grid (hh : 0 < h) (hf : far h x s) (j : Bin h) (hj : labels h x s j)
    (q : ℝ → Q) (π : Policy Q) (hc : compares x q π ζ b h) :
    solid (fun m : Bin h => q (boundary h s m.val))
      (fun m : Bin h => q (boundary h s (m.val+1))) π ζ b j := by
  have good (k : ℕ) (hk : k ≤ j.val) : 1/2+b/3 ≤ freqAt ζ π (q (boundary h s k)) := by
    apply (hc _).1
    have he := (boundary_mono hh s hk).trans (hj hf).1
    simpa only [abs_of_nonneg (sub_nonneg.mpr he)] using hf k
  have low (k : ℕ) (hk : j.val < k) : 1/2+b/3 ≤ 1 - freqAt ζ π (q (boundary h s k)) := by
    apply (hc _).2
    have he := (hj hf).2.trans (boundary_mono hh s hk)
    simpa only [abs_sub_comm x, abs_of_nonneg (sub_nonneg.mpr he)] using hf k
  intro m
  constructor <;> unfold reliable <;> split
  · rename_i a; exact good m.val (show m ≤ j from a)
  · rename_i a; exact low m.val (show j < m from lt_of_not_ge a)
  · rename_i a; exact good (m.val+1) (show m < j from a)
  · rename_i a; exact low (m.val+1) (Nat.lt_succ_of_le (show j ≤ m from le_of_not_gt a))

#print axioms solid_grid

end
end MAIS.O2.Radius
