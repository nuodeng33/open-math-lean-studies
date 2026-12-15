import Std

/-!
Finite encoding in CONTACT-LOOPS §§5–6. The geometric obstructions enter
only through their finite consequences on a trajectory. No restriction
is imposed on the ambient point type or on the dynamics after time j.
-/
namespace ContactEncoding

variable {X A C : Type}

private theorem count_le {α : Type} {xs ys : List α} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp nd
    have h := sub a (by simp)
    have t := ih ht (ys := ys.erase a) (by
      intro b hb
      have ne : b ≠ a := by intro e; exact ha (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub b (by simp [hb])))
    rw [List.length_erase_of_mem h] at t
    have := List.length_pos_of_mem h
    simp only [List.length_cons]
    omega

private theorem flat_length {α β : Type} (xs : List α) (f : α → List β)
    (n : Nat) (h : ∀ a, (f a).length = n) :
    (xs.flatMap f).length = xs.length * n := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

/-- A common predictor incorporates both the unique off-cut letter and
the prescribed departure at E. At other cut points use any default. -/
structure Model (X A C : Type) where
  step : X → A → X
  predict : X → A
  alphabet : List A
  cuts : List C
  E : List X

/-- At an intersection one can select any incident cut. Only a repeat
of that selected cut is needed. The two return implications are bounded
by k and j respectively, with no assumptions on longer loops. -/
structure Trace (m : Model X A C) (x : X) (k j : Nat) where
  p : Nat → X
  a : Nat → A
  cut : Nat → Option C
  start : p 0 = x
  move : ∀ i, i < j → p (i+1) = m.step (p i) (a i)
  allowed : ∀ i, i < j → a i ∈ m.alphabet
  forced : ∀ i, i < j → cut i = none → a i = m.predict (p i)
  listed : ∀ i, i < j → ∀ c, cut i = some c → c ∈ m.cuts
  short : ∀ i l, i < l → l < j → l ≤ i + k →
    ∀ c, cut i = some c → cut l = some c → p i ∈ m.E
  loop : ∀ i l, i < l → l < j → p i ∈ m.E → p i = p l →
    a i = m.predict (p i)

variable {m : Model X A C} {x : X} {k j : Nat}

def blocks (j k : Nat) := (j + k - 1) / k

def budget (m : Model X A C) (j k : Nat) :=
  m.E.length + blocks j k * m.cuts.length

open Classical in
noncomputable def Trace.mark (t : Trace m x k j) (i : Nat) : Option A :=
  if t.a i = m.predict (t.p i) then none else some (t.a i)

open Classical in
private noncomputable def tag (t : Trace m x k j) (i : Nat) : X ⊕ (Nat × Option C) :=
  if t.p i ∈ m.E then .inl (t.p i) else .inr (i / k, t.cut i)

private theorem differs (t : Trace m x k j) {i : Nat} (h : (t.mark i).isSome) :
    t.a i ≠ m.predict (t.p i) := by
  intro eq
  simp [Trace.mark, eq] at h

private theorem incident (t : Trace m x k j) {i : Nat} (hi : i < j)
    (h : (t.mark i).isSome) : ∃ c ∈ m.cuts, t.cut i = some c := by
  cases e : t.cut i with
  | none => exact False.elim (differs t h (t.forced i hi e))
  | some c => exact ⟨c, t.listed i hi c e, rfl⟩

private theorem distinct (t : Trace m x k j) (hk : 0 < k) {i l : Nat}
    (il : i < l) (lj : l < j) (h : (t.mark i).isSome) : tag t i ≠ tag t l := by
  classical
  intro eq
  unfold tag at eq
  split at eq <;> split at eq <;> simp at eq
  · exact differs t h (t.loop i l il lj (by assumption) eq)
  · obtain ⟨c, _, hc⟩ := incident t (by omega) h
    obtain ⟨hd, he⟩ := eq
    have ub := Nat.lt_mul_div_succ l hk
    rw [← hd, Nat.mul_add, Nat.mul_one, Nat.mul_comm k] at ub
    have := Nat.div_mul_le_self i k
    exact (by assumption : t.p i ∉ m.E) (t.short i l il lj (by omega) c hc (he ▸ hc))


noncomputable def Trace.code (t : Trace m x k j) :=
  (List.range j).map t.mark

def weight (s : List (Option A)) := (s.filter Option.isSome).length

/-- Each exceptional departure spends either a distinct point of E,
or a distinct (block number, selected cut) pair. -/
theorem exception_bound (t : Trace m x k j) (hk : 0 < k) :
    weight t.code ≤ budget m j k := by
  classical
  let isExc := Option.isSome ∘ t.mark
  let times := (List.range j).filter isExc
  let row := fun b : Nat => m.cuts.map (fun c => Sum.inr (α := X) (b, some c))
  let slots := m.E.map Sum.inl ++ (List.range (blocks j k)).flatMap row
  have size : slots.length = budget m j k := by
    unfold slots budget
    rw [List.length_append, flat_length _ row m.cuts.length (by intro; simp [row])]
    simp
  have nd : (times.map (tag t)).Nodup := by
    apply List.pairwise_map.mpr
    have lt : times.Pairwise (· < ·) := List.pairwise_lt_range.filter isExc
    rw [List.pairwise_iff_getElem] at lt ⊢
    intro u v hu hv uv
    have h₁ := List.mem_filter.mp (show times[u] ∈ times from List.getElem_mem hu)
    have h₂ := List.mem_filter.mp (show times[v] ∈ times from List.getElem_mem hv)
    exact distinct t hk (lt u v hu hv uv) (List.mem_range.mp h₂.1) h₁.2
  have sub : ∀ z ∈ times.map (tag t), z ∈ slots := by
    intro z hz
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz
    obtain ⟨ij, h⟩ := List.mem_filter.mp hi
    have lt := List.mem_range.mp ij
    apply List.mem_append.mpr
    unfold tag
    split
    · exact .inl (List.mem_map.mpr ⟨_, by assumption, rfl⟩)
    · obtain ⟨c, hc, he⟩ := incident t lt h
      have hb : i / k < blocks j k := by
        apply (Nat.le_div_iff_mul_le hk).mpr
        rw [Nat.succ_mul]
        have := Nat.div_mul_le_self i k
        omega
      exact .inr (List.mem_flatMap.mpr ⟨_, List.mem_range.mpr hb,
        List.mem_map.mpr ⟨c, hc, by rw [he]⟩⟩)
  have bound := count_le nd sub
  rw [size, List.length_map] at bound
  unfold weight Trace.code
  rw [List.filter_map, List.length_map]
  exact bound

def decode (m : Model X A C) (x : X) : List (Option A) → List A
  | [] => []
  | b :: bs =>
    let a := b.getD (m.predict x)
    a :: decode m (m.step x a) bs

def Trace.word (t : Trace m x k j) := (List.range j).map t.a

theorem recover (t : Trace m x k j) : decode m x t.code = t.word := by
  have aux (i n : Nat) (h : i + n ≤ j) :
      decode m (t.p i) ((List.range' i n).map t.mark) =
      (List.range' i n).map t.a := by
    induction n generalizing i with
    | zero => simp [decode]
    | succ n ih =>
      have eq : (t.mark i).getD (m.predict (t.p i)) = t.a i := by
        unfold Trace.mark
        split <;> simp_all only [Option.getD]
      simp only [List.range', List.map_cons, decode, eq, ← t.move i (by omega)]
      rw [ih (i+1) (by omega)]
  simpa [Trace.code, Trace.word, t.start, List.range'_eq_map_range] using aux 0 j (by omega)


/-- Weighted partial binomial sum ∑_{r=0}^b choose(n,r) M^r in Pascal
recurrence form. A zero budget permits only the all-default code. -/
def binomialBound (M : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | n+1, 0 => binomialBound M n 0
  | n+1, b+1 => binomialBound M n (b+1) + M * binomialBound M n b

private def catalog (letters : List A) : Nat → Nat → List (List (Option A))
  | 0, _ => [[]]
  | n+1, b =>
    (catalog letters n b).map (none :: ·) ++
    match b with
    | 0 => []
    | r+1 => letters.flatMap fun a => (catalog letters n r).map (some a :: ·)

private theorem catalog_size (letters : List A) (n b : Nat) :
    (catalog letters n b).length = binomialBound letters.length n b := by
  induction n generalizing b with
  | zero => simp [catalog, binomialBound]
  | succ n ih =>
    cases b with
    | zero => simp [catalog, binomialBound, ih]
    | succ r =>
      simp only [catalog, List.length_append, List.length_map, binomialBound, ih]
      rw [flat_length _ _ (binomialBound letters.length n r) (by intro; simp [ih])]

private theorem catalog_covers (letters : List A) (s : List (Option A)) (b : Nat)
    (hw : weight s ≤ b) (ha : ∀ a, some a ∈ s → a ∈ letters) :
    s ∈ catalog letters s.length b := by
  induction s generalizing b with
  | nil => simp [catalog]
  | cons o s ih =>
    have tail := fun a (h : some a ∈ s) => ha a (by simp [h])
    rw [List.length_cons, catalog.eq_def]
    apply List.mem_append.mpr
    cases o with
    | none =>
      exact .inl (List.mem_map.mpr ⟨s, ih b (by simpa [weight] using hw) tail, rfl⟩)
    | some a =>
      cases b with
      | zero => simp [weight] at hw
      | succ b =>
        exact .inr (List.mem_flatMap.mpr ⟨a, ha a (by simp),
          List.mem_map.mpr ⟨s, ih b (by simpa [weight] using hw) tail, rfl⟩⟩)

/-- From one fixed point, every duplicate-free collection of admissible
words satisfies the binomial estimate. One may use a uniform upper bound
on the exception budget, e.g. replacing |E| by the geometric estimate. -/
theorem multiplicity_bound (m : Model X A C) (x : X) (k j b : Nat)
    (hk : 0 < k) (hb : budget m j k ≤ b)
    (words : List (List A)) (nd : words.Nodup)
    (valid : ∀ w ∈ words, ∃ t : Trace m x k j, t.word = w) :
    words.length ≤ binomialBound m.alphabet.length j b := by
  let pool := (catalog m.alphabet j b).map (decode m x)
  have eq : pool.length = binomialBound m.alphabet.length j b := by
    simp [pool, catalog_size]
  rw [← eq]
  apply count_le nd
  intro w hw
  obtain ⟨t, rfl⟩ := valid w hw
  apply List.mem_map.mpr
  refine ⟨t.code, ?_, recover t⟩
  have hc := catalog_covers m.alphabet t.code b (Nat.le_trans (exception_bound t hk) hb)
  have len : t.code.length = j := by simp [Trace.code]
  rw [len] at hc
  apply hc
  intro a ha
  obtain ⟨i, hi, he⟩ := List.mem_map.mp ha
  unfold Trace.mark at he
  split at he
  · contradiction
  · rw [← Option.some.inj he]
    exact t.allowed i (List.mem_range.mp hi)

private def fullWords (letters : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => letters.flatMap fun a => (fullWords letters n).map (a :: ·)

private theorem full_size (letters : List A) (n : Nat) :
    (fullWords letters n).length = letters.length ^ n := by
  induction n with
  | zero => simp [fullWords]
  | succ n ih =>
    rw [fullWords, flat_length _ _ (letters.length ^ n) (by intro; simp [ih]),
      Nat.pow_succ, Nat.mul_comm]

private theorem full_covers (letters w : List A) (ha : ∀ a ∈ w, a ∈ letters) :
    w ∈ fullWords letters w.length := by
  induction w with
  | nil => simp [fullWords]
  | cons a w ih =>
    rw [List.length_cons, fullWords]
    exact List.mem_flatMap.mpr ⟨a, ha a (by simp),
      List.mem_map.mpr ⟨w, ih (fun z hz => ha z (by simp [hz])), rfl⟩⟩

def shortCount (M : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => shortCount M k + M ^ (k+1)

private def shortWords (letters : List A) : Nat → List (List A)
  | 0 => []
  | k+1 => shortWords letters k ++ fullWords letters (k+1)

private theorem short_size (letters : List A) (k : Nat) :
    (shortWords letters k).length = shortCount letters.length k := by
  induction k with
  | zero => simp [shortWords, shortCount]
  | succ k ih => simp [shortWords, shortCount, ih, full_size]

private theorem short_covers (letters w : List A) (ha : ∀ a ∈ w, a ∈ letters)
    (pos : 0 < w.length) (le : w.length ≤ k) : w ∈ shortWords letters k := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [shortWords]
    apply List.mem_append.mpr
    by_cases e : w.length = k+1
    · exact .inr (e ▸ full_covers letters w ha)
    · exact .inl (ih (by omega))

/-- The geometric input is a partial intersection point for each cut
and prescribed word, covering E. Duplicates among hits are harmless. -/
theorem uniform_budget (m : Model X A C) (j k : Nat) (nd : m.E.Nodup)
    (hit : C → List A → Option X)
    (cover : ∀ y ∈ m.E, ∃ c ∈ m.cuts, ∃ w : List A,
      (∀ a ∈ w, a ∈ m.alphabet) ∧ 0 < w.length ∧ w.length ≤ k ∧ hit c w = some y) :
    budget m j k ≤ m.cuts.length * shortCount m.alphabet.length k +
      blocks j k * m.cuts.length := by
  let row := fun c => (shortWords m.alphabet k).map (hit c)
  let table := m.cuts.flatMap row
  have size : table.length = m.cuts.length * shortCount m.alphabet.length k :=
    flat_length _ row _ (by intro; simp [row, short_size])
  apply Nat.add_le_add_right
  rw [← size]
  apply Nat.le_trans _ (List.length_filterMap_le id table)
  apply count_le nd
  intro y hy
  obtain ⟨c, hc, w, ha, hp, hl, he⟩ := cover y hy
  exact List.mem_filterMap.mpr ⟨some y,
    List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨w, short_covers _ _ ha hp hl, he⟩⟩, rfl⟩

#print axioms uniform_budget
#print axioms exception_bound
#print axioms recover
#print axioms multiplicity_bound

end ContactEncoding
