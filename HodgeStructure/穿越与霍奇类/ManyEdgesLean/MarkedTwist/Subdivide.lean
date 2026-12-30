namespace MarkedTwist

def opposite (x y : Int) : Prop := (0 < x ∧ y < 0) ∨ (x < 0 ∧ 0 < y)

def height (x y : Int) := x.natAbs + y.natAbs

theorem decrease (u v w : Int) (old : opposite u v) (step : opposite (u+v) w) :
    (opposite u w ∧ height (u+v) w < height u w) ∨
    (opposite v w ∧ height (u+v) w < height v w) := by
  unfold opposite height at *
  omega

def below (n : Nat) (xs : List Nat) : Prop := ∀ x ∈ xs, x ≤ n

def splitStep (xs ys : List Nat) : Prop :=
  ∃ m : Nat, m ∈ xs ∧ below m xs ∧ below m ys ∧ ys.count m < xs.count m

theorem split_model (u v : Int) (old : opposite u v)
    (xs : List Nat) (born : List Int)
    (top : below (height u v) xs)
    (prev : ∀ w ∈ born, opposite (u+v) w ∧
        (opposite u w → height u w ∈ (height u v)::xs) ∧
        (opposite v w → height v w ∈ (height u v)::xs)) :
    splitStep ((height u v)::xs) (born.map (height (u+v)) ++ xs) := by
  have h : below (height u v) ((height u v)::xs) := by
    unfold below at *
    grind
  have a (w : Int) (hw : w ∈ born) : height (u+v) w < height u v := by
    obtain ⟨step,p,q⟩ := prev w hw
    rcases decrease _ _ _ old step with ⟨k,z⟩|⟨k,z⟩
    · exact Nat.lt_of_lt_of_le z (h _ (p k))
    · exact Nat.lt_of_lt_of_le z (h _ (q k))
  refine ⟨height u v,by simp,h,?_,?_⟩
  · intro t ht
    rcases List.mem_append.mp ht with hm|ht
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hm
      exact Nat.le_of_lt (a w hw)
    · exact top t ht
  · have bad : height u v ∉ born.map (height (u+v)) := by
      intro hm
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp hm
      have := a w hw
      omega
    rw [List.count_append,List.count_eq_zero_of_not_mem bad]
    simp

theorem stop_bound (n : Nat) (xs : List Nat) (h : below n xs) :
    Acc (fun u v => splitStep v u) xs := by
  induction n generalizing xs with
  | zero =>
    generalize eq : xs.count 0 = k
    induction k using Nat.strongRecOn generalizing xs with
    | ind k ih =>
      constructor
      intro ys step
      obtain ⟨m,hm,_,hy,lt⟩ := step
      have z : m=0 := Nat.eq_zero_of_le_zero (h m hm)
      subst m
      exact ih _ (by omega) ys hy rfl
  | succ n ih =>
    generalize eq : xs.count (n+1) = k
    induction k using Nat.strongRecOn generalizing xs with
    | ind k ch =>
      constructor
      intro ys step
      obtain ⟨m,hm,_,hy,lt⟩ := step
      have p := h m hm
      by_cases e : m=n+1
      · subst m
        exact ch _ (by omega) ys hy rfl
      · apply ih ys
        intro a ha
        have := hy a ha
        omega

theorem no_infinite_splits : WellFounded (fun u v => splitStep v u) := by
  constructor
  intro xs
  apply stop_bound xs.sum xs
  intro x hx
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp hx with h|h
    · omega
    · have u := ih h
      omega

end MarkedTwist
