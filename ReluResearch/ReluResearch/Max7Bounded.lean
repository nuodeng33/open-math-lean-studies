import ReluResearch.Max7

/-! A bias-free integer two-hidden-layer construction on every bounded
integer sample, including arbitrary ties. Width is independent of the bound.
The penalties are sums of first-layer coordinate comparisons. The
inclusion-exclusion recurrence expands to a signed sum of second-layer gates.
-/
namespace Max7.Bounded

def penalty (x : Input) (i : Index) : Int :=
  sumOver indices fun j => max 0 (x j - x i)

-- Standard integer networks can realize these linear combinations of first
-- hidden activations in the preactivation of a second hidden unit.
inductive First : Feature → Prop where
  | pos (i : Index) : First (fun x => max 0 (x i))
  | neg (i : Index) : First (fun x => max 0 (-x i))
  | comparison (i j : Index) : First (fun x => max 0 (x j - x i))
  | add {f g} : First f → First g → First (fun x => f x + g x)
  | scale (c : Int) {f} : First f → First (fun x => c * f x)

inductive TwoHidden : Feature → Prop where
  | hinge {f} : First f → TwoHidden (fun x => max 0 (f x))
  | add {f g} : TwoHidden f → TwoHidden g → TwoHidden (fun x => f x + g x)
  | scale (c : Int) {f} : TwoHidden f → TwoHidden (fun x => c * f x)

private theorem First.sub {f g : Feature} (hf : First f) (hg : First g) :
    First (fun x => f x - g x) := by
  simpa [Int.sub_eq_add_neg] using First.add hf (First.scale (-1) hg)

private theorem TwoHidden.sub {f g : Feature} (hf : TwoHidden f) (hg : TwoHidden g) :
    TwoHidden (fun x => f x - g x) := by
  simpa [Int.sub_eq_add_neg] using TwoHidden.add hf (TwoHidden.scale (-1) hg)

private theorem first_coord (i : Index) : First (fun x => x i) := by
  have eq : (fun x : Input => max 0 (x i) - max 0 (-x i)) = (fun x => x i) := by
    funext x
    omega
  rw [← eq]
  exact (First.pos i).sub (First.neg i)

private theorem second_coord (i : Index) : TwoHidden (fun x => x i) := by
  have eq : (fun x : Input => max 0 (max 0 (x i)) - max 0 (max 0 (-x i))) = (fun x => x i) := by
    funext x
    omega
  rw [← eq]
  exact (TwoHidden.hinge (First.pos i)).sub (.hinge (First.neg i))

private theorem first_sum (xs : List Index) (f : Index → Feature) (hf : ∀ i, First (f i)) :
    First (fun x => sumOver xs (fun j => f j x)) := by
  induction xs with
  | nil => simpa [sumOver] using First.scale 0 (First.pos 0)
  | cons j js ih => exact .add (hf j) ih

private theorem first_penalty (i : Index) : First (fun x => penalty x i) :=
  first_sum indices _ (First.comparison i)

private theorem index_mem : ∀ i : Index, i ∈ indices := by decide

private theorem max_spec (x : Input) :
    (∀ i, x i ≤ maximum x) ∧ ∃ i : Index, maximum x = x i := by
  have h (ls : List Index) (a : Index) :
      let m := ls.foldl (fun z i => max z (x i)) (x a)
      (x a ≤ m ∧ ∀ i ∈ ls, x i ≤ m) ∧ ∃ i : Index, m = x i := by
    induction ls generalizing a with
    | nil => exact ⟨⟨Int.le_refl _, by simp⟩, a, rfl⟩
    | cons j js ih =>
      by_cases hj : x a ≤ x j
      · simp only [List.foldl_cons, Int.max_eq_right hj]
        obtain ⟨⟨h₁, h₂⟩, w⟩ := ih j
        refine ⟨⟨Int.le_trans hj h₁, ?_⟩, w⟩
        intro k hk
        rcases List.mem_cons.mp hk with e | hin
        · simpa [e] using h₁
        · exact h₂ k hin
      · have hj' : x j ≤ x a := by omega
        simp only [List.foldl_cons, Int.max_eq_left hj']
        obtain ⟨⟨h₁, h₂⟩, w⟩ := ih a
        refine ⟨⟨h₁, ?_⟩, w⟩
        intro k hk
        rcases List.mem_cons.mp hk with e | hin
        · simpa [e] using Int.le_trans hj' h₁
        · exact h₂ k hin
  obtain ⟨⟨_, ub⟩, attain⟩ := h indices 0
  exact ⟨fun i => ub i (index_mem i), attain⟩

private theorem sum_nonneg (xs : List Index) (f : Index → Int) (hf : ∀ i, 0 ≤ f i) :
    0 ≤ sumOver xs f := by
  induction xs with
  | nil => simp [sumOver]
  | cons i xs ih => exact Int.add_nonneg (hf i) ih

private theorem le_sum (xs : List Index) (f : Index → Int) (hf : ∀ i, 0 ≤ f i)
    {j : Index} (hj : j ∈ xs) : f j ≤ sumOver xs f := by
  induction xs with
  | nil => simp at hj
  | cons a xs ih =>
    change f j ≤ f a + sumOver xs f
    rcases List.mem_cons.mp hj with e | hin
    · have := sum_nonneg xs f hf
      subst j
      omega
    · have := ih hin
      have := hf a
      omega

private theorem penalty_nonneg (x : Input) (i : Index) : 0 ≤ penalty x i :=
  sum_nonneg indices _ (fun _ => Int.le_max_left _ _)

private theorem penalty_zero_iff (x : Input) (i : Index) :
    penalty x i = 0 ↔ x i = maximum x := by
  obtain ⟨hu, j, hj⟩ := max_spec x
  constructor
  · intro h
    have bound := le_sum indices (fun k => max 0 (x k - x i))
      (fun _ => Int.le_max_left _ _) (index_mem j)
    change max 0 (x j - x i) ≤ penalty x i at bound
    have := hu i
    omega
  · intro hi
    have z (k : Index) : max 0 (x k - x i) = 0 := by
      have := hu k
      omega
    simp [penalty, sumOver, indices, z]

def cancel (bound score debt : Int) : List Int → Int
  | [] => max 0 (score - bound * debt)
  | q :: qs => cancel bound score debt qs - cancel bound score (debt + q) qs

private theorem cancel_spec (bound score : Int) (hb : 0 ≤ bound) (hs : score ≤ bound)
    (qs : List Int) (hq : ∀ q ∈ qs, 0 ≤ q) (debt : Int) (hd : 0 ≤ debt) :
    cancel bound score debt qs =
      if debt = 0 ∧ 0 ∉ qs then max 0 score else 0 := by
  induction qs generalizing debt with
  | nil =>
    by_cases h : debt = 0
    · simp [cancel, h]
    · have h1 : 1 ≤ debt := by omega
      have b := Int.mul_le_mul_of_nonneg_left h1 hb
      simp [cancel, h]
      omega
  | cons q qs ih =>
    have q0 := hq q (by simp)
    have tail : ∀ a ∈ qs, 0 ≤ a := fun a ha => hq a (by simp [ha])
    rw [cancel, ih tail debt hd, ih tail (debt + q) (Int.add_nonneg hd q0)]
    by_cases hd0 : debt = 0 <;> by_cases hq0 : q = 0 <;> by_cases hm : 0 ∈ qs <;>
      simp_all <;> omega

def terms (bound : Int) (x : Input) (prior : List Int) : List Index → Int
  | [] => 0
  | i :: is =>
    cancel bound (x i - x 0) (penalty x i) prior + terms bound x (penalty x i :: prior) is

def network (bound : Int) : Feature := fun x => x 0 + terms bound x [] indices

private theorem cancel_network (bound : Int) (score : Feature) (hs : First score)
    (prior : List Feature) (hp : ∀ f ∈ prior, First f) (debt : Feature) (hd : First debt) :
    TwoHidden (fun x => cancel bound (score x) (debt x) (prior.map (fun f => f x))) := by
  induction prior generalizing debt with
  | nil => exact .hinge (hs.sub (.scale bound hd))
  | cons f fs ih =>
    have tail : ∀ g ∈ fs, First g := fun g hg => hp g (by simp [hg])
    exact (ih tail debt hd).sub (ih tail _ (First.add hd (hp f (by simp))))

private theorem terms_network (bound : Int) (is : List Index)
    (prior : List Feature) (hp : ∀ f ∈ prior, First f) :
    TwoHidden (fun x => terms bound x (prior.map (fun f => f x)) is) := by
  induction is generalizing prior with
  | nil => simpa [terms] using TwoHidden.scale 0 (second_coord 0)
  | cons i is ih =>
    apply TwoHidden.add
    · exact cancel_network bound _ ((first_coord i).sub (first_coord 0)) prior hp _ (first_penalty i)
    · apply ih ((fun x => penalty x i) :: prior)
      intro f hf
      rcases List.mem_cons.mp hf with e | hm
      · subst f; exact first_penalty i
      · exact hp f hm

theorem network_two_hidden (bound : Int) : TwoHidden (network bound) :=
  .add (second_coord 0) (terms_network bound indices [] (by simp))

private theorem terms_spec (bound : Int) (hb : 0 ≤ bound) (x : Input)
    (hx : maximum x - x 0 ≤ bound) (is : List Index) (prior : List Int)
    (hp : ∀ q ∈ prior, 0 ≤ q) :
    terms bound x prior is =
      if (0 ∉ prior ∧ ∃ i ∈ is, x i = maximum x) then maximum x - x 0 else 0 := by
  induction is generalizing prior with
  | nil => simp [terms]
  | cons i is ih =>
    have hs : x i - x 0 ≤ bound := by have := (max_spec x).1 i; omega
    have hinit : 0 ≤ maximum x - x 0 := by have := (max_spec x).1 0; omega
    have htail : ∀ q ∈ penalty x i :: prior, 0 ≤ q := by
      intro q hq
      rcases List.mem_cons.mp hq with e | hin
      · simpa [e] using penalty_nonneg x i
      · exact hp q hin
    rw [terms, cancel_spec bound _ hb hs _ hp _ (penalty_nonneg x i), ih _ htail]
    by_cases seen : 0 ∈ prior <;> by_cases hit : x i = maximum x <;>
      by_cases later : ∃ j ∈ is, x j = maximum x <;>
      simp_all [penalty_zero_iff, eq_comm (a := (0 : Int)) (b := penalty x i),
                Int.max_eq_right hinit]

/-- ReLU network with integer weights and zero biases agrees with MAX7 on
every integer input whose maximum exceeds the first coordinate by at most K. -/
theorem network_correct (bound : Int) (hb : 0 ≤ bound) (x : Input)
    (hx : maximum x - x 0 ≤ bound) : network bound x = maximum x := by
  obtain ⟨i, h⟩ := (max_spec x).2
  have existsMax : ∃ i ∈ indices, x i = maximum x := ⟨i, index_mem i, h.symm⟩
  simp [network, terms_spec bound hb x hx indices [] (by simp), existsMax]
  omega

private def sampleBound (xs : List Input) : Int :=
  xs.foldr (fun x acc => max (maximum x - x 0) acc) 0

private theorem sampleBound_spec (xs : List Input) :
    0 ≤ sampleBound xs ∧ ∀ x ∈ xs, maximum x - x 0 ≤ sampleBound xs := by
  induction xs with
  | nil => simp [sampleBound]
  | cons a xs ih =>
    change 0 ≤ max (maximum a - a 0) (sampleBound xs) ∧ _
    constructor
    · omega
    · intro x hx
      change maximum x - x 0 ≤ max (maximum a - a 0) (sampleBound xs)
      rcases List.mem_cons.mp hx with e | h
      · subst x; omega
      · have := ih.2 x h
        omega

theorem finite_samples (xs : List Input) :
    ∃ f : Feature, TwoHidden f ∧ ∀ x ∈ xs, f x = maximum x := by
  obtain ⟨hb, hx⟩ := sampleBound_spec xs
  exact ⟨_, network_two_hidden (sampleBound xs),
         fun x h => network_correct _ hb x (hx x h)⟩

#print axioms network_correct
#print axioms network_two_hidden
#print axioms finite_samples
end Max7.Bounded
