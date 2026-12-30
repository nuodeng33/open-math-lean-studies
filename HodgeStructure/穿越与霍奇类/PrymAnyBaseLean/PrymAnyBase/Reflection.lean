/-! An elementary inertia spectrum rules out a nontrivial repetition factor. -/
namespace PrymAnyBase

section
variable {R : Type} [Lean.Grind.Field R]

theorem rectangle (a b c d u x : R)
    (hx : a*c=x) (h1 : a*d=u) (h2 : b*c=u) (h3 : b*d=u)
    (hu : u ≠ 0) : x=u := by
  have h : (a*c)*(b*d)=(a*d)*(b*c) := by grind
  rw [hx,h3,h1,h2] at h
  grind

theorem repeat_impossible {ι κ : Type} (a : ι → R) (b : κ → R)
    (i : ι) (k : κ) (u x : R) (hu : u ≠ 0) (hne : x ≠ u)
    (h : a i*b k=x) (hrest : ∀ j l, j ≠ i ∨ l ≠ k → a j*b l=u)
    (hi : ∃ j, j ≠ i) : ∀ l, l=k := by
  obtain ⟨j,hj⟩ := hi
  intro l
  by_cases e : l=k
  · exact e
  · exact (hne (rectangle (a i) (a j) (b k) (b l) u x h
        (hrest i l (.inr e)) (hrest j k (.inl hj))
        (hrest j l (.inl hj)) hu)).elim

theorem pair_exists (x y z : R) (h : x ≠ 0) (hp : (2:R) ≠ 0) :
    x+y ≠ 0 ∨ x+z ≠ 0 ∨ y+z ≠ 0 := by grind

theorem coincidence (a b c : R) (xy : a+b=0) (xz : a+c=0)
    (yz : b+c=0) : 2*a=0 := by grind

theorem recover (a b c x y z : R) (hp : (2:R) ≠ 0)
    (ab : a+b=x+y) (ac : a+c=x+z) (bc : b+c=y+z) :
    a=x ∧ b=y ∧ c=z := by
  have h := coincidence (a-x) (b-y) (c-z) (by grind) (by grind) (by grind)
  grind

theorem table_recovery {ι : Type} (a b : ι → R) (hp : (2:R) ≠ 0)
    (size : ∀ i : ι, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (pairs : ∀ i j, i ≠ j → a i+a j=b i+b j) :
    a=b := by
  funext i
  obtain ⟨j,k,ij,ik,jk⟩ := size i
  exact (recover _ _ _ _ _ _ hp (pairs i j ij) (pairs i k ik) (pairs j k jk)).1

end

section
variable {G : Type} [Lean.Grind.AddCommGroup G]

theorem double_zero (a b c : G)
    (ab : a+b=0) (ac : a+c=0) (bc : b+c=0) : a+a=0 := by
  have eq : a=b := by
    have h := congrArg (fun x : G => x + -c) (ac.trans bc.symm)
    simpa only [Lean.Grind.AddCommMonoid.add_assoc, Lean.Grind.AddCommGroup.add_neg_cancel,
      Lean.Grind.AddCommMonoid.add_zero] using h
  exact (congrArg (fun x : G => a+x) eq).trans ab

theorem cyclic_recovery {ι : Type} (x y : ι → G)
    (odd : ∀ a : G, a+a=0 → a=0)
    (size : ∀ i : ι, ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k)
    (pairs : ∀ i j, i ≠ j → (x i-y i)+(x j-y j)=0) :
    x=y := by
  funext i
  obtain ⟨j,k,ij,ik,jk⟩ := size i
  have hh := odd _ (double_zero _ _ _ (pairs i j ij) (pairs i k ik) (pairs j k jk))
  have h := congrArg (fun z : G => z+y i) hh
  simpa only [Lean.Grind.AddCommGroup.sub_eq_add_neg, Lean.Grind.AddCommMonoid.add_assoc,
    Lean.Grind.AddCommGroup.neg_add_cancel,
    Lean.Grind.AddCommMonoid.zero_add, Lean.Grind.AddCommMonoid.add_zero] using h

end
end PrymAnyBase
