module

public import LogRank.Strips
public import LogRank.LargeBlockLibrary

/-! A library of rank-bounded strips fixes the speaking side and
the list of admissible subproblems before seeing either input.
Every subset on that side contains a proportionally large thin
subset. Conversely one can cover just the distinct representatives
and reinsert all repeated rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank

variable {X Y : Type} {q q' k k' h d : ℕ}

/-- A finite cover by members of a hereditary family yields a dense
member in every subset. -/
theorem Library.extracts [Fintype X] {P : Finset X → Prop} (h : Library P Finset.univ k)
    (hk : 0 < k) (empty : P ∅) (down : ∀ A B, A ⊆ B → P B → P A) :
    Extracts P k := by
  classical
  obtain ⟨F,hF,hP,hcov⟩ := h
  intro S
  by_cases hs : S.Nonempty
  · obtain ⟨x,_⟩ := hs
    obtain ⟨U,hu,_⟩ := hcov x (Finset.mem_univ _)
    let g (A : Finset X) := S ∩ A
    obtain ⟨B,hb,hmax⟩ := F.exists_max_image (fun A => (g A).card) ⟨U,hu⟩
    have he : S ⊆ F.biUnion g := by
      intro y hy
      obtain ⟨A,ha,hya⟩ := hcov y (Finset.mem_univ _)
      exact Finset.mem_biUnion.mpr ⟨A,ha,Finset.mem_inter.mpr ⟨hy,hya⟩⟩
    exact ⟨g B,Finset.inter_subset_left,
      (Finset.card_le_card he).trans ((Finset.card_biUnion_le_card_mul F g _ hmax).trans
        (Nat.mul_le_mul_right _ hF)), down _ _ Finset.inter_subset_right (hP _ hb)⟩
  have hz := Finset.not_nonempty_iff_eq_empty.mp hs
  exact ⟨S,le_rfl,Nat.le_mul_of_pos_left _ hk,hz.symm ▸ empty⟩

theorem Library.weaken {P Q : Finset X → Prop} {S : Finset X} (h : Library P S k)
    (hp : ∀ T, P T → Q T) (hk : k ≤ k') : Library Q S k' := by
  obtain ⟨F,hF,hP,hc⟩ := h
  exact ⟨F,hF.trans hk,fun t ht => hp t (hP t ht),hc⟩

theorem thin_empty (f : X → Y → Bool) (q : ℕ) : Thin f q ∅ := by
  have hz : bitMatrix (strip f ∅) = 0 := by
    ext i _
    exact (Finset.notMem_empty _ i.property).elim
  unfold Thin
  rw [hz,Matrix.rank_zero]
  exact Nat.zero_le _

theorem Thin.subset {f : X → Y → Bool} {S T : Finset X}
    (h : Thin f q T) (hst : S ⊆ T) : Thin f q S :=
  (rank_input_le (bitMatrix (strip f T))
    (fun i : ↥S => (⟨i.val,hst i.property⟩ : ↥T)) id).trans h

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def StripLibrary (f : X → Y → Bool) (q k : ℕ) : Prop :=
  Library (Thin f q) Finset.univ k ∨ Library (Thin (Function.swap f) q) Finset.univ k

theorem StripLibrary.direction (h : StripLibrary f q k) (hk : 0 < k) :
    Direction f q k := by
  rcases h with h | h
  · exact Or.inl (h.extracts hk (thin_empty f q) (fun _ _ hst ht => ht.subset hst))
  exact Or.inr (h.extracts hk (thin_empty _ q) (fun _ _ hst ht => ht.subset hst))

theorem StripLibrary.mono (h : StripLibrary f q k) (hq : q ≤ q') (hk : k ≤ k') :
    StripLibrary f q' k' := by
  rcases h with h | h
  · exact Or.inl (h.weaken (fun _ ht => Nat.le_trans ht hq) hk)
  exact Or.inr (h.weaken (fun _ ht => Nat.le_trans ht hq) hk)

theorem StripLibrary.compute (hs : StripLibrary f q k) (hk : k ≤ 2^h)
    (step : ∀ (U V : Type) [Fintype U] [Fintype V] (g : U → V → Bool),
      (bitMatrix g).rank ≤ q → Computes g d) :
    Computes f (h+d) := by
  rcases hs with hl | hr
  · exact hl.compute hk f (fun _ ht => step _ _ _ ht)
  exact (hr.compute hk (Function.swap f) (fun _ ht => step _ _ _ ht)).swap

theorem stripLibrary_of_covers {n m : ℕ} (h₀ : Covers f false n) (h₁ : Covers f true m) :
    StripLibrary f (((bitMatrix f).rank+1)/2) (n+m) :=
  thin_library_of_covers h₀ h₁

omit [Fintype X] [Fintype Y] in
theorem Library.pull_thin {U V : Type} [Fintype U] {S : Finset X}
    (h : Library (Thin f q) S k) (l : U → X) (r : V → Y) (hl : ∀ u, l u ∈ S) :
    Library (Thin (fun u v => f (l u) (r v)) q) Finset.univ k := by
  classical
  obtain ⟨F,hF,hP,hcov⟩ := h
  let G (A : Finset X) := Finset.univ.filter (fun u => l u ∈ A)
  refine ⟨F.image G,Finset.card_image_le.trans hF,?_,?_⟩
  · intro B hB
    obtain ⟨A,hA,rfl⟩ := Finset.mem_image.mp hB
    let a (x : ↥(G A)) : ↥A := ⟨l x,(Finset.mem_filter.mp x.property).2⟩
    exact (rank_input_le (bitMatrix (strip f A)) a r).trans (hP A hA)
  intro u _
  obtain ⟨A,hA,hu⟩ := hcov (l u) (hl u)
  exact ⟨G A,Finset.mem_image_of_mem _ hA,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hu⟩⟩

theorem StripLibrary.pullInputs {U V : Type} [Fintype U] [Fintype V]
    (h : StripLibrary f q k) (l : U → X) (r : V → Y) :
    StripLibrary (fun u v => f (l u) (r v)) q k := by
  rcases h with h | h
  · exact Or.inl (h.pull_thin l r (fun _ => Finset.mem_univ _))
  exact Or.inr (h.pull_thin r l (fun _ => Finset.mem_univ _))

theorem Extracts.thin_library (he : Extracts (Thin f q) k) (hk : 0 < k) :
    Library (Thin f q) Finset.univ (k*((bitMatrix f).rank+1)) := by
  classical
  let A := Finset.univ.image (representative f)
  have ha : A.card ≤ 2 ^ (bitMatrix f).rank := Finset.card_image_le.trans
    (by rw [Finset.card_univ]; exact row_card f)
  have hlt : A.card < 2 ^ ((bitMatrix f).rank+1) :=
    ha.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self _))
  let g := representative f ∘ Set.rangeFactorization f
  have hg (x) : g x ∈ A := Finset.mem_image_of_mem _ (Finset.mem_univ _)
  have hh : (fun x y => f (g x) (id y)) = f := by
    funext x y
    exact congrFun (representative_apply f (Set.rangeFactorization f x)) y
  have h := (he.library hk hlt).pull_thin g id hg
  rwa [hh] at h

/-- The conversion cost only depends on the real rank, even when
the input list contains arbitrarily many repetitions. -/
theorem Direction.stripLibrary (he : Direction f q k) (hk : 0 < k) :
    StripLibrary f q (k*((bitMatrix f).rank+1)) := by
  rcases he with he | he
  · exact Or.inl (he.thin_library hk)
  right
  rw [← swap_rank f]
  exact he.thin_library hk

theorem reduced_stripLibrary (f : X → Y → Bool) (q k : ℕ) :
    StripLibrary (reduced f) q k ↔ StripLibrary f q k := by
  refine ⟨fun h => ?_,fun h => h.pullInputs (representative f) (representative (Function.swap f))⟩
  have hh := h.pullInputs (Set.rangeFactorization f) (Set.rangeFactorization (Function.swap f))
  rwa [reduced_recover] at hh

end LogRank
