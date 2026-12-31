import DefectLiftJoint

namespace DefectLift

variable {I A B C D : Type*} {E F G : I → Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (F i)] [∀ i, AddCommGroup (G i)]

variable (T : ∀ i, Diagram A B C D (E i) (F i) (G i))

def Every : Prop :=
  ∀ (c : C) (y : ∀ i, F i), (∀ i, Closed (T i) c (y i)) → Shared T c y

def Vanish (i₀ : I) : Prop :=
  ∀ t, (T i₀).e t = 0 → ∃ x, (T i₀).d x = t

theorem every_of_vanish (i₀ : I) (hd : ∀ i, (T i).d = (T i₀).d)
    (he : ∀ i, (T i).e = (T i₀).e) (h : ∀ i, Solves (T i))
    (v : Vanish T i₀) : Every T := by
  intro c y hy
  choose t s hts using fun i => h i c (y i) (hy i)
  refine agree_suffices T i₀ hts ?_
  intro i
  rw [hd i]
  apply v
  rw [map_sub,(hts i₀).1,← he i,(hts i).1,sub_self]

theorem vanish_of_every {i₀ j : I} (hne : i₀ ≠ j)
    (hd : ∀ i, (T i).d = (T i₀).d) (he : ∀ i, (T i).e = (T i₀).e)
    (m : ∀ i, MonoOne (T i)) (a : Every T) : Vanish T i₀ := by
  classical
  intro t ht
  let x : I → B := fun i => if i = j then t else 0
  let y : ∀ i, F i := fun i => (T i).v (x i)
  have hx : ∀ i, Correct (T i) 0 (y i) (x i) 0 := by
    intro i
    refine ⟨?_,by rw [map_zero,add_zero]⟩
    rw [he i]
    by_cases e : i = j <;> simp [x,e,ht]
  have sh := a 0 y (fun i => compatible (T i) (hx i))
  have b := (shared_iff T i₀ hd m (s:=fun _ => 0) hx).mp sh j
  simpa [hd j,x,hne] using b

theorem simultaneous_criterion {i₀ j : I} (hne : i₀ ≠ j)
    (hd : ∀ i, (T i).d = (T i₀).d) (he : ∀ i, (T i).e = (T i₀).e)
    (h : ∀ i, (MonoTwo (T i) ∧ OntoOne (T i)) ∧ MonoOne (T i) ∧
        OntoZero (T i) ∧ MonoZero (T i)) :
    Every T ↔ Vanish T i₀ := by
  have g := fun i => (exact_descent (T i)).mpr (h i)
  have m := fun i => (comparison_of_rigid _ ((gauge_iff _).mp (g i).2)).1
  exact ⟨vanish_of_every T hne hd he m,every_of_vanish T i₀ hd he (fun i => (g i).1)⟩

end DefectLift
