import JetBandRange

namespace JetBand

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {F : Layers A} {G : Layers B} {H : Layers C}

structure Boundary (D : Step F G) (E : Step G H) (n k d u v c : ℕ) where
  lo : ℕ → AddSubgroup A
  mid : ℕ → AddSubgroup B
  sq : ∀ x, diff E (diff D x) = 0
  stable : ∀ i a, a ∈ lo i → ∀ j, diff D (unitCol i a) j ∈ mid j
  extent : ∀ i x, x ∈ mid i → x ≠ 0 → k+1 ≤ i ∧ i ≤ n+1
  localExact : ∀ i b, k+1 ≤ i → i+b = n+1 → Room d u v c (n-b) →
    ∀ x, x ∈ mid i → E.v i x = 0 → ∃ a ∈ lo i, D.v i a = x

variable {D : Step F G} {E : Step G H} {n k d u v c : ℕ}
  (M : Boundary D E n k d u v c)

theorem close_column (hd : n ≤ d) (p : Room d u v c k) {i : ℕ}
    {x : B} (hx : x ∈ M.mid i) (he : E.v i x = 0) :
    ∃ a ∈ M.lo i, D.v i a = x := by
  by_cases h : x = 0
  · exact ⟨0,(M.lo i).zero_mem,(map_zero _).trans h.symm⟩
  obtain ⟨hi,hj⟩ := M.extent i x hx h
  have hs : i + (n+1-i) = n+1 := by omega
  exact M.localExact i _ hi hs (room_for_rows p hd hi hs).2 x hx he

theorem vertical_zero {x : ℕ → B} (he : diff E x = 0) {i : ℕ}
    (before : ∀ j, j < i → x j = 0) : E.v i (x i) = 0 := by
  have hi := congrFun he i
  cases i with
  | zero => exact hi
  | succ j => simpa only [diff_succ,before j (by omega),map_zero,
      add_zero,Pi.zero_apply] using hi

theorem trim_step (hd : n ≤ d) (p : Room d u v c k)
    {x : ℕ → B} (hx : ∀ i, x i ∈ M.mid i) (he : diff E x = 0) (r : ℕ) :
    ∃ w, (∀ i, w i ∈ M.lo i) ∧ (∀ i, (x-diff D w) i ∈ M.mid i) ∧
      ∀ i, i < r → (x-diff D w) i = 0 := by
  induction r with
  | zero =>
    refine ⟨0,fun i => (M.lo i).zero_mem,?_,fun _ h => by omega⟩
    simpa only [map_zero,sub_zero] using hx
  | succ j ih =>
    obtain ⟨w,hw,hs,hb⟩ := ih
    have closed : diff E (x-diff D w) = 0 := by rw [map_sub,M.sq,he,sub_zero]
    obtain ⟨a,ha,ha'⟩ := close_column M hd p (hs j) (vertical_zero closed hb)
    refine ⟨w+unitCol j a,?_,?_,?_⟩
    · intro i
      refine (M.lo i).add_mem (hw i) ?_
      unfold unitCol
      split
      · subst i; exact ha
      · exact (M.lo i).zero_mem
    · intro i
      rw [map_add,← sub_sub,Pi.sub_apply]
      exact (M.mid i).sub_mem (hs i) (M.stable j a ha i)
    · intro i hi
      rw [map_add,← sub_sub,Pi.sub_apply]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl | lt
      · rw [diff_at,ha',sub_self]
      · rw [diff_before D lt,hb i lt,sub_zero]

theorem kernel_exact (hd : n ≤ d) (p : Room d u v c k)
    {x : ℕ → B} (hx : ∀ i, x i ∈ M.mid i) (he : diff E x = 0) :
    ∃ w, (∀ i, w i ∈ M.lo i) ∧ diff D w = x := by
  obtain ⟨w,hw,hs,hb⟩ := trim_step M hd p hx he (n+2)
  refine ⟨w,hw,(sub_eq_zero.mp ?_).symm⟩
  funext i
  by_contra h
  have hi := (M.extent _ _ (hs i) h).2
  exact h (hb i (by omega))

end JetBand
