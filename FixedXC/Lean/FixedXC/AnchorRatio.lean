module

public import FixedXC.Window
public import FixedXC.Defs
public import FixedXC.Anchor

/-!
The Plücker identity on two overlapping windows forces the larger cross
ratio in both. This yields a basis in which successive ratios double.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace FixedXC.Thinning

variable {r m : ℕ}

/-- The signed maximal minors of increasing tuples are strictly positive. -/
def Oriented (P : Wide r m → Row r) (σ : ℝ) : Prop :=
  ∀ e : Fin r ↪o Wide r m, 0 < σ * (Matrix.of (P ∘ e)).det

/-- Two small overlapping ratios contradict the relation on rows a, b, d, e. -/
private theorem large {ι : Type} [LinearOrder ι] (D : ι → ι → ℝ)
    (rel : ∀ a b c d, D a c * D b d = D a b * D c d + D a d * D b c)
    {a b c d e : ι} (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (pos : ∀ x y, a ≤ x → x < y → y ≤ e → 0 < D x y)
    (agree : D a b * D c d ≤ D a d * D b c ↔ D b c * D d e ≤ D b e * D c d) :
    2 * (D a b * D c d) ≤ D a c * D b d := by
  have hbd := hbc.trans hcd
  have had := hab.trans hbd
  have hbe := hbd.trans hde
  have hae := hab.trans hbe
  have pbc := pos b c hab.le hbc (hcd.trans hde).le
  have pcd := pos c d (hab.trans hbc).le hcd hde.le
  have pad := pos a d le_rfl had hde.le
  have pbe := pos b e hab.le hbe le_rfl
  have pae := pos a e le_rfl hae le_rfl
  have pbd := pos b d hab.le hbd hde.le
  rw [rel a b c d, two_mul, add_le_add_iff_left]
  by_contra! h
  have h' : D b e * D c d < D b c * D d e := lt_of_not_ge
    (fun hu ↦ h.not_ge (agree.mpr hu))
  have bad : D a d * D b e < D a b * D d e := by
    apply lt_of_mul_lt_mul_right _ (mul_pos pbc pcd).le
    calc
      _ = (D a d * D b c) * (D b e * D c d) := by ring
      _ < (D a b * D c d) * (D b c * D d e) :=
        mul_lt_mul h h'.le (mul_pos pbe pcd) ((mul_pos pad pbc).trans h).le
      _ = _ := by ring
  rw [rel a b d e] at bad
  exact (lt_add_of_pos_right (D a b * D d e) (mul_pos pae pbd)).not_ge bad.le

private theorem double {P : Wide r m → Row r} {σ : ℝ} (hσ : σ ≠ 0)
    (ho : Oriented P σ) (hs : Stable P) {p q : Fin r}
    (hpq : Near p q) {i j : Fin m} (hij : i < j) :
    let D (x y : Wide r m) := σ * minor p q (P ∘ flank m p) (P x) (P y)
    2 * (D (left m p) (middle r i) * D (middle r j) (right m q)) ≤
      D (left m p) (middle r j) * D (middle r i) (right m q) := by
  have h₁ : left m p < middle r i := by change p.val < r + i.val; omega
  have h₂ := (middle r).strictMono hij
  have h₃ : middle r j < right m q := by change r + j.val < r + m + 2*q.val; omega
  have h₄ : right m q < spare m q := Nat.lt_succ_self _
  let H := P ∘ flank m p
  let D (x y : Wide r m) := σ * minor p q H (P x) (P y)
  refine large D ?_ h₁ h₂ h₃ h₄ ?_ ?_
  · intro a b c d
    have hne : p ≠ q := by unfold Near at hpq; omega
    simpa only [D, mul_mul_mul_comm σ _ σ, mul_add] using
      congrArg (fun x ↦ σ * σ * x) (plucker hne H (P a) (P b) (P c) (P d))
  · intro x y hl hxy hr
    let e := OrderEmbedding.ofStrictMono _ (pair_strict hpq ⟨hl, hxy, hr⟩)
    have hh : Function.update (Function.update H p (P x)) q (P y) = P ∘ e := by
      funext j
      change _ = P ((Function.update (Function.update (flank m p) p x) q y) j)
      simp only [Function.update_apply, H, Function.comp_apply]
      split_ifs <;> rfl
    unfold D minor
    rw [hh]
    exact ho e
  · have ht : 0 < σ * σ := mul_self_pos.mpr hσ
    simp only [D, mul_mul_mul_comm σ _ σ, mul_le_mul_iff_right₀ ht]
    exact overlap hs hpq hij

theorem anchor_pos {P : Wide r m → Row r} {σ : ℝ} (ho : Oriented P σ) (p : Fin r)
    (x : Wide r m) (hl : left m p ≤ x) (hr : x ≤ right m p) :
    0 < σ * anchor (P ∘ left m) (P ∘ right m) p (P x) := by
  let f (i : Fin r) := if i < p then left m i else if i = p then x else right m i
  have hf : StrictMono f := by
    intro i j hij
    change p.val ≤ x.val at hl
    change x.val ≤ r + m + 2*p.val at hr
    simp only [f, left, right]
    split_ifs <;> simp only [Fin.lt_def] <;> omega
  let e := OrderEmbedding.ofStrictMono f hf
  have hh : (fun s ↦ if s < p then (P ∘ left m) s else if s = p then P x else (P ∘ right m) s) =
      P ∘ e := by
    funext s
    change _ = P (f s)
    simp only [Function.comp_apply, f]
    split_ifs <;> rfl
  unfold anchor
  rw [hh]
  exact ho e

private theorem two_slots (P : Wide r m → Row r) {p q : Fin r} (hpq : Near p q)
    (x : Wide r m) :
    minor p q (P ∘ flank m p) (P (left m p)) (P x) =
      anchor (P ∘ left m) (P ∘ right m) q (P x) ∧
    minor p q (P ∘ flank m p) (P x) (P (right m q)) =
      anchor (P ∘ left m) (P ∘ right m) p (P x) := by
  unfold Near at hpq
  constructor <;> apply congrArg (fun B ↦ (Matrix.of B).det) <;> funext i <;>
    simp only [Function.update_apply, Function.comp_apply, flank] <;>
    split_ifs <;> first | rfl | omega | subst_vars; rfl

private theorem ratio_extend (x y : Row r) (hx : ∀ a, 0 < x a) (hy : ∀ a, 0 < y a)
    (step : ∀ a b, Near a b → 2 * (x b * y a) ≤ x a * y b) :
    ∀ a b, a < b → 2 * (x b * y a) ≤ x a * y b := by
  cases r with
  | zero => exact fun a ↦ Fin.elim0 a
  | succ r =>
    let f (i : Fin (r+1)) := y i / x i
    have h (a b : Fin (r+1)) : 2 * f a ≤ f b ↔ 2 * (x b * y a) ≤ x a * y b := by
      unfold f
      rw [← mul_div_assoc, div_le_div_iff₀ (hx a) (hx b)]
      ring_nf
    have hm : Monotone f := by
      apply Fin.monotone_iff_le_succ.mpr
      intro i
      have hp := div_pos (hy i.castSucc) (hx i.castSucc)
      have hle : f i.castSucc ≤ 2 * f i.castSucc := by
        rw [two_mul]
        exact le_add_of_nonneg_right hp.le
      exact hle.trans ((h _ _).mpr (step _ _ (show Near i.castSucc i.succ by rfl)))
    intro a b hab
    let t : Fin (r+1) := ⟨a.val+1, by omega⟩
    exact (h a b).mp (((h a t).mpr (step a t rfl)).trans (hm (show t ≤ b from hab)))

/-- Evaluate each central point against the same signed determinant basis. -/
def scaled (P : Wide r m → Row r) (σ : ℝ) (i : Fin m) (p : Fin r) : ℝ :=
  σ * anchor (P ∘ left m) (P ∘ right m) p (P (middle r i))

theorem rapid_scaled {P : Wide r m → Row r} {σ : ℝ} (hσ : σ ≠ 0)
    (ho : Oriented P σ) (hs : Stable P) : Rapid 2 (scaled P σ) := by
  have pos (i : Fin m) (p : Fin r) : 0 < scaled P σ i p :=
    anchor_pos ho p (middle r i)
      (by change p.val ≤ r + i.val; omega)
      (by change r + i.val ≤ r + m + 2*p.val; omega)
  refine ⟨pos, fun i j hij ↦ ratio_extend _ _ (pos i) (pos j) ?_⟩
  intro p q hpq
  have h := double hσ ho hs hpq hij
  dsimp only at h
  rw [(two_slots P hpq (middle r i)).1, (two_slots P hpq (middle r j)).2,
    (two_slots P hpq (middle r j)).1, (two_slots P hpq (middle r i)).2, mul_comm
      (σ * anchor _ _ q (P (middle r j)))] at h
  exact h

theorem span_scaled {P : Wide r m → Row r} {σ : ℝ} (hσ : σ ≠ 0)
    (ho : Oriented P σ) (w : Row r) :
    ∃ c : Row r, ∀ i : Fin m,
      (∑ j, P (middle r i) j * w j) = ∑ j, scaled P σ i j * c j := by
  have h (p : Fin r) :
      anchor (P ∘ left m) (P ∘ right m) p ((P ∘ left m) p) ≠ 0 := by
    have hpos := anchor_pos ho p (left m p) le_rfl
      (by change p.val ≤ r + m + 2*p.val; omega)
    exact (mul_ne_zero_iff.mp hpos.ne').2
  obtain ⟨c, hc⟩ := anchor_span (P ∘ left m) (P ∘ right m) h σ hσ w
  exact ⟨c, fun i ↦ hc (P (middle r i))⟩

end FixedXC.Thinning
