module

public import FixedXC.AnchorDefs
public import FixedXC.Ramsey

/-!
The central sample has one left anchor and two right anchors per
coordinate. In two adjacent slots, one extra right anchor allows two
overlapping windows of four, with the other determinant rows unchanged.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC.Thinning

variable {r m : ℕ}

abbrev Wide (r m : ℕ) := Fin (r + m + 2 * r)

def left (m : ℕ) (i : Fin r) : Wide r m := ⟨i.val, by omega⟩

def middle (r : ℕ) : Fin m ↪o Wide r m :=
  OrderEmbedding.ofStrictMono (fun i ↦ ⟨r + i.val, by omega⟩)
    (fun _ _ h ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left h r))

def right (m : ℕ) (i : Fin r) : Wide r m := ⟨r + m + 2 * i.val, by omega⟩

def spare (m : ℕ) (i : Fin r) : Wide r m := ⟨r + m + 2 * i.val + 1, by omega⟩

def flank (m : ℕ) (p i : Fin r) : Wide r m := if i < p then left m i else right m i

abbrev Near (p q : Fin r) : Prop := p.val + 1 = q.val

abbrev Inside (p q : Fin r) (x y : Wide r m) : Prop :=
  left m p ≤ x ∧ x < y ∧ y ≤ spare m q

/-- Inserting two internal rows in consecutive slots preserves the order. -/
theorem pair_strict {p q : Fin r} (hpq : Near p q) {x y : Wide r m}
    (h : Inside p q x y) : StrictMono (Function.update (Function.update (flank m p) p x) q y) := by
  obtain ⟨hl, hxy, hr⟩ := h
  change p.val ≤ x.val at hl
  change y.val ≤ r + m + 2*q.val + 1 at hr
  change x.val < y.val at hxy
  unfold Near at hpq
  intro i j hij
  simp only [Function.update_apply, flank, left, right]
  split_ifs <;> simp only [Fin.lt_def] <;> omega

/-- The comparison on two variable determinant rows. -/
def Outer (p q : Fin r) (H : Fin r → Row r) (x y z w : Row r) : Prop :=
  minor p q H x y * minor p q H z w ≤ minor p q H x w * minor p q H y z

def low (i : Fin r) : Fin (r+2) := ⟨i.val, by omega⟩
def high (i : Fin r) : Fin (r+2) := ⟨i.val + 2, by omega⟩

/-- One bit for each pair of slots. Only the bits for adjacent slots are needed. -/
def colour (P : Fin (r+2) → Row r) (p q : Fin r) : Bool := by
  classical
  exact decide (Outer p q (fun i ↦ P (if i < p then low i else high i))
    (P (low p)) (P (low q)) (P (high p)) (P (high q)))

/-- Embed four increasing samples into their window among the fixed rows. -/
private def pick (p q : Fin r) (a b c d : Wide r m) (i : Fin (r+2)) : Wide r m :=
  ⟨if i.val < p.val then i.val
   else if i.val = p.val then a.val
   else if i.val = q.val then b.val
   else if i.val = p.val + 2 then c.val
   else if i.val = q.val + 2 then d.val
   else r + m + 2 * (i.val - 2), by split_ifs <;> omega⟩

private theorem pick_strict {p q : Fin r} (hpq : Near p q)
    {a b c d : Wide r m} (hl : left m p ≤ a) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hr : d ≤ spare m q) :
    StrictMono (pick p q a b c d) := by
  change p.val ≤ a.val at hl
  change d.val ≤ r + m + 2*q.val + 1 at hr
  change a.val < b.val at hab
  change b.val < c.val at hbc
  change c.val < d.val at hcd
  unfold Near at hpq
  intro i j hij
  simp only [pick, Fin.mk_lt_mk]
  split_ifs <;> omega

private theorem colour_pick (P : Wide r m → Row r) {p q : Fin r}
    (hpq : Near p q) (a b c d : Wide r m) :
    colour (P ∘ pick p q a b c d) p q = true ↔
      Outer p q (P ∘ flank m p) (P a) (P b) (P c) (P d) := by
  unfold Near at hpq
  have h₀ : pick p q a b c d (low p) = a := by
    ext
    simp [pick, low]
  have h₁ : pick p q a b c d (low q) = b := by
    ext
    simp [pick, low, ← hpq]
  have h₂ : pick p q a b c d (high p) = c := by
    ext
    simp [pick, high, ← hpq]
  have h₃ : pick p q a b c d (high q) = d := by
    ext
    simp [pick, high, ← hpq]
    split_ifs <;> omega
  have h (x y : Row r) :
      minor p q (fun i ↦ P (pick p q a b c d (if i < p then low i else high i))) x y =
        minor p q (P ∘ flank m p) x y := by
    apply congrArg (fun B ↦ (Matrix.of B).det)
    funext i
    by_cases hi : i = q
    · simp [hi]
    by_cases hj : i = p
    · simp [hj, show p ≠ q by omega]
    rw [Function.update_of_ne hi, Function.update_of_ne hi,
      Function.update_of_ne hj, Function.update_of_ne hj]
    simp only [Function.comp_apply]
    apply congrArg P
    apply Fin.ext
    by_cases hik : i < p
    · simp [hik, flank, low, pick, left, show i.val < p.val from hik]
    · simp only [flank, ite_eq_right hik, pick, high, right]
      split_ifs <;> omega
  simp only [colour, Function.comp_apply, h₀, h₁, h₂, h₃, decide_eq_true_eq, Outer, h]

/-- The entire vector of comparison bits is independent of the ordered tuple. -/
def Stable (P : Wide r m → Row r) : Prop :=
  ∀ t u : Fin (r+2) ↪o Wide r m, colour (P ∘ t) = colour (P ∘ u)

/-- The two windows of four have the same comparison. -/
theorem overlap {P : Wide r m → Row r} (hs : Stable P) {p q : Fin r}
    (hpq : Near p q) {i j : Fin m} (hij : i < j) :
    Outer p q (P ∘ flank m p) (P (left m p)) (P (middle r i)) (P (middle r j)) (P (right m q)) ↔
    Outer p q (P ∘ flank m p) (P (middle r i)) (P (middle r j)) (P (right m q)) (P (spare m q)) := by
  have h₁ : left m p < middle r i := by change p.val < r + i.val; omega
  have h₂ := (middle r).strictMono hij
  have h₃ : middle r j < right m q := by change r + j.val < r + m + 2*q.val; omega
  have h₄ : right m q < spare m q := Nat.lt_succ_self _
  let t := OrderEmbedding.ofStrictMono _ (pick_strict hpq le_rfl h₁ h₂ h₃ h₄.le)
  let u := OrderEmbedding.ofStrictMono _ (pick_strict hpq h₁.le h₂ h₃ h₄ le_rfl)
  exact (colour_pick P hpq _ _ _ _).symm.trans
    ((iff_of_eq (congrArg (fun f ↦ f p q = true) (hs t u))).trans (colour_pick P hpq _ _ _ _))

end FixedXC.Thinning
