module

public import PolygonXC.CyclePath

/-! Cut potentials along an ascending path and the resulting closed-path bound. -/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace PolygonXC.Cycle

variable {ι : Type*} [LinearOrder ι] {C : ι → ι → ℝ}

/-- A cost of `z` covers the descending portion through the cut `(s,t]`. -/
def Payment (C : ι → ι → ℝ) (s t : ι) (z : ℝ) : Prop :=
  1 ≤ z ∧ ∃ f : ι → ℝ, (∀ k, 0 < f k) ∧ (∀ l, l ≤ s → f l = 1) ∧
    (∀ k, s < k → k ≤ t → 1 ≤ z * f k) ∧
    (∀ k l, s < k → k ≤ t → l < k → f k ≤ C k l * f l)

theorem Payment.mono {s t : ι} {z w : ℝ} (h : Payment C s t z) (hz : z ≤ w) :
    Payment C s t w := by
  obtain ⟨h1, f, hf, hl, hc, hs⟩ := h
  exact ⟨h1.trans hz, f, hf, hl, fun k sk kt =>
    (hc k sk kt).trans (mul_le_mul_of_nonneg_right hz (hf k).le), hs⟩

/-- Concatenating two consecutive cuts. On the second cut, rescale its potential
    by the reciprocal of the price of the first cut. -/
theorem Payment.join (hp : ∀ i j, 0 < C i j) {s a t : ι} {p q : ℝ}
    (hsa : s < a) (h : Payment C s a p) (g : Payment C a t q) :
    Payment C s t (p * q) := by
  obtain ⟨hp1, f, hf, fl, fc, fs⟩ := h
  obtain ⟨hq1, g, hg, gl, gc, gs⟩ := g
  have pp : 0 < p := zero_lt_one.trans_le hp1
  refine ⟨one_le_mul_of_one_le_of_one_le hp1 hq1,
    fun k => if k ≤ a then f k else g k / p, ?_, ?_, ?_, ?_⟩
  · intro k
    dsimp only
    split
    · exact hf k
    · exact div_pos (hg k) pp
  · intro k hk
    dsimp only
    rw [ite_eq_left (hk.trans hsa.le), fl k hk]
  · intro k sk kt
    dsimp only
    by_cases hka : k ≤ a
    · rw [ite_eq_left hka]
      exact (fc k sk hka).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right pp.le hq1) (hf k).le)
    · rw [ite_eq_right hka, ← mul_div_assoc]
      have hkc := gc k (lt_of_not_ge hka) kt
      apply (le_div_iff₀ pp).mpr
      rw [one_mul, mul_assoc]
      exact le_mul_of_one_le_right pp.le hkc
  · intro k l sk kt lk
    dsimp only
    by_cases hka : k ≤ a
    · rw [ite_eq_left hka, ite_eq_left (lk.le.trans hka)]
      exact fs k l sk hka lk
    have hgk := gs k l (lt_of_not_ge hka) kt lk
    rw [ite_eq_right hka]
    by_cases hla : l ≤ a
    · rw [ite_eq_left hla]
      rw [gl l hla, mul_one] at hgk
      have hlf : 1 ≤ p * f l := by
        rcases le_or_gt l s with hls | hsl
        · rw [fl l hls, mul_one]
          exact hp1
        · exact fc l hsl hla
      apply (div_le_iff₀ pp).mpr
      rw [mul_assoc, mul_comm (f l)]
      exact hgk.trans (le_mul_of_one_le_right (hp k l).le hlf)
    · rw [ite_eq_right hla, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hgk pp.le

theorem Rise.payment (hp : ∀ i j, 0 < C i j)
    (he : ∀ i j, i < j → Payment C i j (C i j))
    {s t : ι} {z : ℝ} (r : Rise C s t z) :
    Payment C s t z := by
  induction r with
  | edge h => exact he _ _ h
  | cons h _ ih => exact Payment.join hp h (he _ _ h) ih
  | mono _ h ih => exact ih.mono h

theorem Rise.pos (hp : ∀ i j, 0 < C i j)
    {s t : ι} {z : ℝ} (r : Rise C s t z) :
    0 < z := by
  induction r with
  | edge _ => exact hp _ _
  | cons _ _ ih => exact mul_pos (hp _ _) ih
  | mono _ h ih => exact ih.trans_le h

/-- The cost of a reversed rising path bounds a descending change of potential. -/
theorem Rise.descend (hp : ∀ i j, 0 < C i j)
    {s t : ι} {z : ℝ} (r : Rise (fun i j => C j i) s t z)
    (f : ι → ℝ) (hf : ∀ k, 0 < f k)
    (hs : ∀ k l, s < k → k ≤ t → l < k → f k ≤ C k l * f l) :
    f t ≤ z * f s := by
  induction r with
  | edge h => exact hs _ _ h le_rfl h
  | @cons s a t z h tail ih =>
    have hh : f t ≤ z * f a := ih (fun k l ak => hs k l (h.trans ak))
    have hfa := hs a s h tail.lt.le h
    have hpos := tail.pos (fun i j => hp j i)
    rw [mul_comm (C a s), mul_assoc]
    exact hh.trans (mul_le_mul_of_nonneg_left hfa hpos.le)
  | mono _ h ih =>
    exact (ih hs).trans (mul_le_mul_of_nonneg_right h (hf _).le)

theorem mountain (hp : ∀ i j, 0 < C i j)
    (he : ∀ i j, i < j → Payment C i j (C i j))
    {s t : ι} {z w : ℝ} (up : Rise C s t z) (down : Rise (fun i j => C j i) s t w) :
    1 ≤ z * w := by
  obtain ⟨hz, f, hf, hl, hc, hs⟩ := up.payment hp he
  have hd := down.descend hp f hf hs
  rw [hl s le_rfl, mul_one] at hd
  exact (hc t up.lt le_rfl).trans (mul_le_mul_of_nonneg_left hd (zero_le_one.trans hz))

omit [LinearOrder ι] in
private theorem constant_path (hd : ∀ i, C i i = 1) (s : ι) (l : List ι)
    (hs : ∀ v ∈ l, v = s) : cost C s l s = 1 := by
  induction l with
  | nil => exact hd s
  | cons a l ih =>
    have he := hs a List.mem_cons_self
    rw [cost_cons, he, hd, one_mul]
    exact ih (fun v hv => hs v (List.mem_cons_of_mem _ hv))

/-- Rotate at a minimum and split at a maximum. Compress both halves under
    the induction hypothesis on strictly shorter closed paths. -/
theorem closed_cost (hp : ∀ i j, 0 < C i j) (hd : ∀ i, C i i = 1)
    (ho : Ordered C) (ht : Ordered (fun i j => C j i))
    (he : ∀ i j, i < j → Payment C i j (C i j))
    (n : ℕ) (s : ι) (l : List ι) (hlen : l.length < n) :
    1 ≤ cost C s l s := by
  induction n generalizing s l with
  | zero => exact (Nat.not_lt_zero _ hlen).elim
  | succ n ih =>
    obtain ⟨a, r, hr, low, rot⟩ := rotate_min C s l
    rw [← rot]
    let t := (a :: r).max (by simp)
    have high : ∀ v ∈ a :: r, v ≤ t := fun _ hv => List.le_max_of_mem hv
    rcases (high a List.mem_cons_self).eq_or_lt with h | hat
    · have same : ∀ v ∈ r, v = a := fun v hv =>
        (high v (List.mem_cons_of_mem _ hv) |>.trans h.ge).antisymm (low v hv)
      exact (constant_path hd a r same).ge
    have htmem : t ∈ a :: r := List.max_mem (by simp)
    obtain ⟨p, q, e⟩ := List.append_of_mem
      ((List.mem_cons.mp htmem).resolve_left hat.ne')
    have box : ∀ v ∈ p ++ t :: q, a ≤ v ∧ v ≤ t := by
      rw [← e]
      exact fun v hv => ⟨low v hv, high v (List.mem_cons_of_mem _ hv)⟩
    rw [e, List.length_append, List.length_cons] at hr
    have hup := compress hp hd ho n ih hat p (by omega)
      (fun v hv => box v (List.mem_append_left _ hv))
    have htrev : ∀ i (b : List ι), b.length < n → 1 ≤ cost (fun j k => C k j) i b i := by
      intro i b h
      rw [cost_reverse]
      exact ih _ _ (by simpa using h)
    have hdn := compress (fun i j => hp j i) hd ht n htrev hat q.reverse
      (by rw [List.length_reverse]; omega)
      (fun v hv => box v (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_reverse.mp hv))))
    rw [cost_reverse, List.reverse_reverse] at hdn
    rw [e, cost_append]
    exact mountain hp he hup hdn

end PolygonXC.Cycle
