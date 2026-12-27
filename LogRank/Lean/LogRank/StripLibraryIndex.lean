module

public import LogRank.StripLibrary

/-! The Boolean indexing table separates the two possible directions.
The side consisting of all words needs exponentially many strips at
half rank. The coordinate side needs just two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} {k q r : ℕ}

theorem thin_card_of_injective [Fintype Y] {f : X → Y → Bool} (hi : Function.Injective f)
    {S : Finset X} (hs : Thin f q S) : S.card ≤ 2^q := by
  have hu : Function.Injective (strip f S) :=
    fun _ _ h => Subtype.ext (hi h)
  have hb := (Fintype.card_le_of_injective (Set.rangeFactorization (strip f S))
    (Set.rangeFactorization_injective.mpr hu)).trans (row_card (strip f S))
  rw [Fintype.card_coe] at hb
  exact hb.trans (Nat.pow_le_pow_right (by decide : 0 < 2) hs)

theorem thin_card_of_library [Fintype X] [Fintype Y] {f : X → Y → Bool}
    (hi : Function.Injective f) (h : Library (Thin f q) Finset.univ k) :
    Fintype.card X ≤ k*2^q := by
  classical
  obtain ⟨F,hF,hP,hc⟩ := h
  have hu : Finset.univ ⊆ F.biUnion id := fun x hx => Finset.mem_biUnion.mpr (hc x hx)
  rw [← Finset.card_univ]
  exact (Finset.card_le_card hu).trans ((Finset.card_biUnion_le_card_mul F id _
    (fun S hS => thin_card_of_injective hi (hP S hS))).trans (Nat.mul_le_mul_right _ hF))

/-- One input is the full Boolean cube and the other a coordinate index. -/
def indexTable (r : ℕ) (x : Fin r → Bool) (i : Fin r) := x i

theorem index_rank (r : ℕ) : (bitMatrix (indexTable r)).rank = r := by
  have hinj : Function.Injective (indexTable r) := fun _ _ h => h
  have h := row_card (indexTable r)
  have hh := (Fintype.card_le_of_injective (Set.rangeFactorization (indexTable r))
    (Set.rangeFactorization_injective.mpr hinj)).trans h
  have h₁ : 2^r ≤ 2^(bitMatrix (indexTable r)).rank := by simpa using hh
  exact le_antisymm (by simpa using Matrix.rank_le_card_width (bitMatrix (indexTable r)))
    ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h₁)

theorem index_row_lower (h : Library (Thin (indexTable r) q) Finset.univ k) :
    2^r ≤ k*2^q := by
  simpa using thin_card_of_library (f := indexTable r) (fun _ _ h => h) h

theorem index_extract_lower (h : Extracts (Thin (indexTable r) q) k) :
    2^r ≤ k*2^q := by
  obtain ⟨T,_,hh,ht⟩ := h Finset.univ
  have hcard := thin_card_of_injective (f := indexTable r) (fun _ _ h => h) ht
  simpa using hh.trans (Nat.mul_le_mul_left _ hcard)

/-- Any table can partition its first input into k groups of size
at most q whenever the cardinal inequality holds. -/
theorem thin_library_small_inputs [Fintype X] (f : X → Y → Bool) (hc : Fintype.card X ≤ k*q) :
    Library (Thin f q) Finset.univ k := by
  classical
  obtain ⟨e⟩ : Nonempty (X ↪ Fin k × Fin q) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hc)
  let A i := Finset.univ.filter fun x => (e x).1 = i
  have hA (i) : (A i).card ≤ q := by
    let a (x : ↥(A i)) := (e x.val).2
    have hi : Function.Injective a := by
      intro x y he
      have hx : (e x.val).1 = i := (Finset.mem_filter.mp x.property).2
      have hy : (e y.val).1 = i := (Finset.mem_filter.mp y.property).2
      exact Subtype.ext (e.injective (Prod.ext (hx.trans hy.symm) he))
    simpa using Fintype.card_le_of_injective _ hi
  refine ⟨Finset.univ.image A,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro S hS
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hS
    exact (Matrix.rank_le_card_height _).trans (by simpa using hA i)
  intro x hx
  exact ⟨A (e x).1,Finset.mem_image_of_mem _ (Finset.mem_univ _),Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

theorem index_column_rank (S : Finset (Fin r)) :
    (bitMatrix (strip (Function.swap (indexTable r)) S)).rank = S.card := by
  let g := strip (Function.swap (indexTable r)) S
  have hall : Function.Surjective (Function.swap g) := by
    intro x
    refine ⟨Function.extend (Subtype.val : ↥S → Fin r) x (fun _ => false),?_⟩
    funext i
    exact Function.Injective.extend_apply Subtype.val_injective x (fun _ => false) i
  have hsur : Function.Surjective (fun u : Set.range (Function.swap g) => u.val) := by
    intro a
    exact ⟨⟨a,hall a⟩,rfl⟩
  have h := (Fintype.card_le_of_surjective _ hsur).trans (column_card g)
  have hh : 2^S.card ≤ 2^(bitMatrix g).rank := by simpa using h
  exact le_antisymm (by simpa using Matrix.rank_le_card_height (bitMatrix g))
    ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp hh)

theorem index_column_library_iff :
    Library (Thin (Function.swap (indexTable r)) q) Finset.univ k ↔ r ≤ k*q := by
  constructor
  · rintro ⟨F,hF,hP,hc⟩
    have hu : Finset.univ ⊆ F.biUnion id := fun x hx => Finset.mem_biUnion.mpr (hc x hx)
    have hb (S) (hs : S ∈ F) : S.card ≤ q := (index_column_rank S).symm.trans_le (hP S hs)
    simpa using (Finset.card_le_card hu).trans
      ((Finset.card_biUnion_le_card_mul F id q hb).trans (Nat.mul_le_mul_right q hF))
  intro h
  exact thin_library_small_inputs _ (by simpa using h)

/-- At rank 2q, halving from the column side costs exactly two
strips. From the row side even the extraction denominator must be
at least 2^q. -/
theorem index_half (q : ℕ) (hq : 0 < q) :
    (bitMatrix (indexTable (2*q))).rank = 2*q ∧
    (∀ k, Library (Thin (Function.swap (indexTable (2*q))) q) Finset.univ k ↔ 2 ≤ k) ∧
    (∀ k, Extracts (Thin (indexTable (2*q)) q) k → 2^q ≤ k) ∧
    (∀ k, Library (Thin (indexTable (2*q)) q) Finset.univ k → 2^q ≤ k) := by
  refine ⟨index_rank _,fun k => ?_,fun k he => ?_,fun k hl => ?_⟩
  · rw [index_column_library_iff]
    exact ⟨fun h => Nat.le_of_mul_le_mul_right h hq,fun h => Nat.mul_le_mul_right _ h⟩
  · have h := index_extract_lower he
    rw [two_mul,pow_add] at h
    exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos q)
  have h := index_row_lower hl
  rw [two_mul,pow_add] at h
  exact Nat.le_of_mul_le_mul_right h (Nat.two_pow_pos q)

/-- Fixing a prefix leaves only one constant column direction in
addition to the free suffix coordinates. -/
theorem index_row_prefix (a b : ℕ) :
    Library (Thin (indexTable (a+b)) (b+1)) Finset.univ (2^a) := by
  classical
  let initial (x : Fin (a+b) → Bool) (i : Fin a) := x (Fin.castAdd b i)
  let A (z : Fin a → Bool) := Finset.univ.filter (fun x => initial x = z)
  refine ⟨Finset.univ.image A,Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro S hS
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hS
    let M := bitMatrix (strip (indexTable (a+b)) (A z))
    let L : Option (Fin b) → (↥(A z) → ℝ) :=
      fun j => j.elim (fun _ => 1) (fun i => M.col (Fin.natAdd a i))
    have hs : Submodule.span ℝ (Set.range M.col) ≤ Submodule.span ℝ (Set.range L) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      cases j using Fin.addCases with
      | left i =>
        have he : M.col (Fin.castAdd b i) = (if z i then (1:ℝ) else 0) • L none := by
          funext x
          have hx : x.val (Fin.castAdd b i) = z i :=
            congrFun (Finset.mem_filter.mp x.property).2 i
          change (if x.val (Fin.castAdd b i) then (1:ℝ) else 0) = _ * 1
          rw [hx,mul_one]
        rw [he]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self none))
      | right i => exact Submodule.subset_span ⟨some i,rfl⟩
    change M.rank ≤ b+1
    rw [← Matrix.finrank_span_range_col]
    exact (Submodule.finrank_mono hs).trans ((finrank_range_le_card L).trans (by simp))
  intro x hx
  exact ⟨A (initial x),Finset.mem_image_of_mem _ (Finset.mem_univ _),
    Finset.mem_filter.mpr ⟨hx,rfl⟩⟩

theorem index_half_row_upper (q : ℕ) (hq : 0 < q) :
    Library (Thin (indexTable (2*q)) q) Finset.univ (2^(q+1)) := by
  have h := index_row_prefix (q+1) (q-1)
  rwa [show q+1+(q-1) = 2*q by omega,show q-1+1 = q by omega] at h

theorem Thin.insert_zero [DecidableEq X] [Fintype Y] {f : X → Y → Bool} {S : Finset X}
    (h : Thin f q S) {x : X} (hx : ∀ i, f x i = false) : Thin f q (insert x S) := by
  let A := bitMatrix (strip f S)
  let B := bitMatrix (strip f (insert x S))
  have hs : Submodule.span ℝ (Set.range B.row) ≤ Submodule.span ℝ (Set.range A.row) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨y,hy⟩,rfl⟩
    rcases Finset.mem_insert.mp hy with hxy | hy'
    · have hv : B.row ⟨y,hy⟩ = 0 := by
        funext i
        change (if f y i then (1:ℝ) else 0) = 0
        simp [hxy,hx]
      rw [hv]
      exact Submodule.zero_mem _
    exact Submodule.subset_span ⟨⟨y,hy'⟩,rfl⟩
  have hh := Submodule.finrank_mono hs
  rw [Matrix.finrank_span_range_row,Matrix.finrank_span_range_row] at hh
  exact hh.trans h

/-- Removing zero before extracting saves one slot in each thin set,
since the zero word can always be reinserted at no rank cost. -/
theorem index_nonzero_capacity (h : Extracts (Thin (indexTable r) q) k) :
    2^r - 1 ≤ k*(2^q - 1) := by
  let z : Fin r → Bool := fun _ => false
  obtain ⟨T,ht,hsize,hT⟩ := h (Finset.univ.erase z)
  have hz : z ∉ T := fun h => (Finset.mem_erase.mp (ht h)).1 rfl
  have hh := thin_card_of_injective (f := indexTable r) (fun _ _ h => h)
    (hT.insert_zero (x := z) (fun _ => rfl))
  rw [Finset.card_insert_of_notMem hz] at hh
  rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at hsize
  simpa using hsize.trans (Nat.mul_le_mul_left k (show T.card ≤ 2^q - 1 by omega))

theorem index_half_strict (hq : 0 < q)
    (h : Extracts (Thin (indexTable (2*q)) q) k) : 2^q + 1 ≤ k := by
  have h₁ := index_nonzero_capacity h
  have h₂ : 1 < 2^q := one_lt_pow₀ (by decide) hq.ne'
  have h₃ : (2^q + 1)*(2^q - 1) = 2^(2*q) - 1 := by
    rw [Nat.add_mul,one_mul,Nat.mul_sub_left_distrib,mul_one,two_mul,pow_add]
    have hh := Nat.mul_le_mul_left (2^q) h₂.le
    rw [mul_one] at hh
    omega
  exact Nat.le_of_mul_le_mul_right (h₃.trans_le h₁) (by omega)

theorem index_halving_gap (hq : 0 < q)
    (h : Library (Thin (indexTable (2*q)) q) Finset.univ k) : 2^q + 1 ≤ k := by
  have hk : 0 < k := by
    by_contra! hbad
    have hh := index_row_lower h
    rw [Nat.eq_zero_of_le_zero hbad,zero_mul] at hh
    exact (Nat.two_pow_pos _).not_ge hh
  exact index_half_strict hq (h.extracts hk (thin_empty _ _) (fun _ _ he h => h.subset he))

end LogRank
