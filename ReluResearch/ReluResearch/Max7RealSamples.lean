import ReluResearch.Max7Real
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-! Finite samples can be arbitrary real vectors. An integer gain chosen for
the finite data set suppresses every positive deficit. All gates are bias-free.
-/
namespace Max7.RealSamples

open RealModel
noncomputable section

private def q (x : Row) (i : Index) : ℝ := ∑ j : Index, max 0 (x j - x i)

private theorem maxSpec (x : Row) :
    (∀ i, x i ≤ realMax x) ∧ ∃ i : Index, realMax x = x i := by
  have aux (ls : List Index) (a : Index) :
      let m := ls.foldl (fun z i => max z (x i)) (x a)
      (x a ≤ m ∧ ∀ i ∈ ls, x i ≤ m) ∧ ∃ i : Index, m = x i := by
    induction ls generalizing a with
    | nil => exact ⟨⟨le_rfl, by simp⟩, a, rfl⟩
    | cons j js ih =>
      rcases le_total (x a) (x j) with h | h
      · simp only [List.foldl_cons, max_eq_right h]
        obtain ⟨⟨h₁, h₂⟩, w⟩ := ih j
        exact ⟨⟨h.trans h₁, by simpa [h₁] using And.intro h₁ h₂⟩, w⟩
      · simp only [List.foldl_cons, max_eq_left h]
        obtain ⟨⟨h₁, h₂⟩, w⟩ := ih a
        exact ⟨⟨h₁, by simpa using And.intro (h.trans h₁) h₂⟩, w⟩
  obtain ⟨⟨_, ub⟩, w⟩ := aux indices 0
  have mem : ∀ i : Index, i ∈ indices := by decide
  exact ⟨fun i => ub i (mem i), w⟩

private theorem q_nn (x : Row) (i : Index) : 0 ≤ q x i :=
  Finset.sum_nonneg (fun _ _ => le_max_left _ _)

private theorem q_zero (x : Row) (i : Index) : q x i = 0 ↔ x i = realMax x := by
  obtain ⟨ub, k, hk⟩ := maxSpec x
  constructor
  · intro hz
    have h : max 0 (x k - x i) ≤ q x i :=
      Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) => le_max_left 0 (x j - x i))
        (Finset.mem_univ k)
    have := le_max_right 0 (x k - x i)
    have := ub i
    linarith
  · intro h
    apply Finset.sum_eq_zero
    intro j _
    exact max_eq_left (by have := ub j; linarith)

private def safe (k b d : ℝ) : Prop := 0 ≤ d ∧ (d = 0 ∨ b ≤ k * d)

private theorem safe_add {k b a d : ℝ} (hk : 0 ≤ k) (ha : safe k b a)
    (hd : safe k b d) : safe k b (a + d) := by
  refine ⟨add_nonneg ha.1 hd.1, ?_⟩
  rcases ha.2 with h | h
  · simpa [h] using hd.2
  · exact Or.inr (h.trans (mul_le_mul_of_nonneg_left (by linarith [hd.1]) hk))

private theorem finiteGain (xs : List Row) :
    ∃ K : ℕ, ∀ x ∈ xs, ∀ i, safe K (realMax x - x 0) (q x i) := by
  have mono {a b : ℕ} (h : a ≤ b) {s d : ℝ} (hs : safe a s d) : safe b s d := by
    refine ⟨hs.1, hs.2.imp_right (fun h' => h'.trans ?_)⟩
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast h) hs.1
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨old, ho⟩ := ih
    let need (i : Index) := ⌈(realMax x - x 0) / q x i⌉₊
    let rowBound := Finset.univ.sup need
    refine ⟨max old rowBound, ?_⟩
    intro y hy i
    rcases List.mem_cons.mp hy with e | h
    · subst y
      apply mono (le_max_right old rowBound)
      apply mono (Finset.le_sup (f := need) (Finset.mem_univ i))
      refine ⟨q_nn _ _, ?_⟩
      by_cases hz : q x i = 0
      · exact Or.inl hz
      · apply Or.inr
        exact (div_le_iff₀ (lt_of_le_of_ne (q_nn x i) (Ne.symm hz))).mp (Nat.le_ceil _)
    · exact mono (le_max_left old rowBound) (ho y h i)

private def cancel (k score debt : ℝ) : List ℝ → ℝ
  | [] => max 0 (score - k * debt)
  | p :: ps => cancel k score debt ps - cancel k score (debt + p) ps

private theorem cancel_spec {k score b : ℝ} (hk : 0 ≤ k) (hs : score ≤ b)
    (ps : List ℝ) (hp : ∀ p ∈ ps, safe k b p) (d : ℝ) (hd : safe k b d) :
    cancel k score d ps = if d = 0 ∧ 0 ∉ ps then max 0 score else 0 := by
  induction ps generalizing d with
  | nil =>
    rcases hd.2 with h | h
    · simp [h, cancel]
    · by_cases e : d = 0
      · simp [e, cancel]
      · simp [e, cancel, max_eq_left (sub_nonpos.mpr (hs.trans h))]
  | cons p ps ih =>
    have sp := hp p (by simp)
    have tail : ∀ u ∈ ps, safe k b u := fun u hu => hp u (by simp [hu])
    rw [cancel, ih tail d hd, ih tail (d+p) (safe_add hk hd sp)]
    have z : d + p = 0 ↔ d = 0 ∧ p = 0 := by
      constructor
      · intro h; constructor <;> linarith [hd.1, sp.1]
      · rintro ⟨h, h'⟩; simp [h, h']
    by_cases ed : d = 0 <;> by_cases ep : p = 0 <;> by_cases mem : 0 ∈ ps <;>
      simp_all [eq_comm (a := (0 : ℝ)) (b := p)]

private def terms (K : ℕ) (x : Row) (prior : List ℝ) : List Index → ℝ
  | [] => 0
  | i :: is => cancel K (x i - x 0) (q x i) prior + terms K x (q x i :: prior) is

private def network (K : ℕ) : Map7 := fun x => x 0 + terms K x [] indices

private theorem terms_spec (K : ℕ) (x : Row) (h : ∀ i, safe K (realMax x - x 0) (q x i))
    (is : List Index) (ps : List ℝ) (hp : ∀ u ∈ ps, safe K (realMax x - x 0) u) :
    terms K x ps is =
      if (0 ∉ ps ∧ ∃ i ∈ is, x i = realMax x) then realMax x - x 0 else 0 := by
  induction is generalizing ps with
  | nil => simp [terms]
  | cons i is ih =>
    have hs := sub_le_sub_right ((maxSpec x).1 i) (x 0)
    have hgap := sub_nonneg.mpr ((maxSpec x).1 0)
    have more : ∀ u ∈ q x i :: ps, safe (K : ℝ) (realMax x - x 0) u := by
      intro u hu; rcases List.mem_cons.mp hu with e | m
      · simpa [e] using h i
      · exact hp u m
    rw [terms, cancel_spec (Nat.cast_nonneg K) hs ps hp _ (h i), ih _ more]
    by_cases seen : 0 ∈ ps <;> by_cases hit : x i = realMax x <;>
      by_cases later : ∃ j ∈ is, x j = realMax x <;>
      simp_all [q_zero, eq_comm (a := (0 : ℝ)) (b := q x i)]

private theorem net_ok (K : ℕ) (x : Row) (h : ∀ i, safe K (realMax x - x 0) (q x i)) :
    network K x = realMax x := by
  obtain ⟨i, hi⟩ := (maxSpec x).2
  have mem : ∀ i : Index, i ∈ indices := by decide
  have w : ∃ i ∈ indices, x i = realMax x := ⟨i, mem i, hi.symm⟩
  simp [network, terms_spec K x h _ [] (by simp), w]

private theorem fsub {f g : Map7} (hf : First f) (hg : First g) :
    First (fun x => f x - g x) := by simpa [sub_eq_add_neg] using First.add hf (First.scale (-1) hg)

private theorem ssub {f g : Map7} (hf : TwoHidden f) (hg : TwoHidden g) :
    TwoHidden (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using TwoHidden.add hf (TwoHidden.scale (-1) hg)

private theorem posDiff (a : ℝ) : max 0 a - max 0 (-a) = a := by
  rcases le_total a 0 with h | h
  · rw [max_eq_left h, max_eq_right (by linarith : 0 ≤ -a)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith : -a ≤ 0)]; ring

private theorem fcoord (i : Index) : First (fun x => x i) := by
  simpa only [posDiff] using fsub (First.pos i) (First.neg i)

private theorem scoord (i : Index) : TwoHidden (fun x => x i) := by
  have idem (a : ℝ) : max 0 (max 0 a) = max 0 a := max_eq_right (le_max_left _ _)
  simpa only [idem, posDiff] using
    ssub (TwoHidden.hinge (First.pos i)) (TwoHidden.hinge (First.neg i))

private theorem firstQ (i : Index) : First (fun x => q x i) := by
  have aux (s : Finset Index) : First (fun x : Row => ∑ j ∈ s, max 0 (x j - x i)) := by
    induction s using Finset.induction_on with
    | empty => simpa using First.scale 0 (First.pos 0)
    | insert a s ha ih => simpa [Finset.sum_insert ha] using First.add (First.comparison i a) ih
  exact aux Finset.univ

private theorem cancelDepth (K : ℕ) (score : Map7) (hs : First score)
    (ps : List Map7) (hp : ∀ f ∈ ps, First f) (d : Map7) (hd : First d) :
    TwoHidden (fun x => cancel K (score x) (d x) (ps.map (fun f => f x))) := by
  induction ps generalizing d with
  | nil => simpa using TwoHidden.hinge (fsub hs (First.scale (K : ℤ) hd))
  | cons f fs ih =>
    have tail : ∀ g ∈ fs, First g := fun g hg => hp g (by simp [hg])
    exact ssub (ih tail d hd) (ih tail _ (First.add hd (hp f (by simp))))

private theorem termsDepth (K : ℕ) (is : List Index) (ps : List Map7)
    (hp : ∀ f ∈ ps, First f) : TwoHidden (fun x => terms K x (ps.map (fun f => f x)) is) := by
  induction is generalizing ps with
  | nil => simpa [terms] using TwoHidden.scale 0 (scoord 0)
  | cons i is ih =>
    apply TwoHidden.add
    · exact cancelDepth K _ (fsub (fcoord i) (fcoord 0)) ps hp _ (firstQ i)
    · apply ih ((fun x => q x i) :: ps)
      intro f hf; rcases List.mem_cons.mp hf with e | hm
      · simpa [e] using firstQ i
      · exact hp f hm

/-- Exact interpolation on any finite list of arbitrary real seven-vectors
by a zero-bias real-input network with integer weights and two hidden layers. -/
theorem interpolate_real_samples (xs : List Row) :
    ∃ f : Map7, TwoHidden f ∧ ∀ x ∈ xs, f x = realMax x := by
  obtain ⟨K, hK⟩ := finiteGain xs
  exact ⟨network K, .add (scoord 0) (termsDepth K indices [] (by simp)),
         fun x hx => net_ok K x (hK x hx)⟩

private def Hom (f : Map7) : Prop := ∀ (x : Row) (t : ℝ), 0 ≤ t →
  f (fun i => t * x i) = t * f x

private theorem pscale {t : ℝ} (ht : 0 ≤ t) (a : ℝ) :
    max 0 (t * a) = t * max 0 a := by
  simpa only [mul_zero] using (mul_max_of_nonneg (a := t) 0 a ht).symm

private theorem firstHom {f : Map7} (h : First f) : Hom f := by
  induction h with
  | pos i => exact fun x t ht => pscale ht (x i)
  | neg i => intro x t ht; simp only [← mul_neg, pscale ht]
  | comparison i j => intro x t ht; simp only [← mul_sub, pscale ht]
  | add _ _ ef eg => intro x t ht; simp only [ef x t ht, eg x t ht, mul_add]
  | scale c _ ef => intro x t ht; simp [ef x t ht, mul_left_comm]

private theorem twoHom {f : Map7} (h : TwoHidden f) : Hom f := by
  induction h with
  | hinge h => intro x t ht; simp only [firstHom h x t ht, pscale ht]
  | add _ _ ef eg => intro x t ht; simp only [ef x t ht, eg x t ht, mul_add]
  | scale c _ ef => intro x t ht; simp [ef x t ht, mul_left_comm]

private theorem maxHom : Hom realMax := by
  intro x t ht
  have aux (ls : List Index) (a : ℝ) :
      ls.foldl (fun z i => max z (t * x i)) (t * a) = t * ls.foldl (fun z i => max z (x i)) a := by
    induction ls generalizing a with
    | nil => rfl
    | cons i ls ih =>
      simp only [List.foldl_cons]
      simpa only [mul_max_of_nonneg _ _ ht] using ih (max a (x i))
  exact aux indices (x 0)

/-- Scaling the seven inputs by the same nonnegative scalar scales their maximum. -/
theorem realMax_posHom (x : Row) (t : ℝ) (ht : 0 ≤ t) :
    realMax (fun i => t * x i) = t * realMax x := maxHom x t ht

/-- One network also matches the whole nonnegative real ray through each sample. -/
theorem interpolate_real_rays (xs : List Row) :
    ∃ f : Map7, TwoHidden f ∧ ∀ x ∈ xs, ∀ t : ℝ, 0 ≤ t →
      f (fun i => t * x i) = realMax (fun i => t * x i) := by
  obtain ⟨f, hf, h⟩ := interpolate_real_samples xs
  refine ⟨f, hf, fun x hx t ht => ?_⟩
  rw [twoHom hf x t ht, maxHom x t ht, h x hx]

#print axioms interpolate_real_samples
#print axioms interpolate_real_rays
end
end Max7.RealSamples
