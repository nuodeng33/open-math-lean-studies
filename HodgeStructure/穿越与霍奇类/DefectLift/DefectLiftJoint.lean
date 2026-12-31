import DefectLiftGauge

namespace DefectLift

variable {I A B C D : Type*} {E F G : I → Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [∀ i, AddCommGroup (E i)] [∀ i, AddCommGroup (F i)] [∀ i, AddCommGroup (G i)]

variable (T : ∀ i, Diagram A B C D (E i) (F i) (G i))
variable {c : C} {y : ∀ i, F i} {t : I → B} {s : ∀ i, E i}

def Shared (c : C) (y : ∀ i, F i) :=
  ∃ (t : B) (s : ∀ i, E i), ∀ i, Correct (T i) c (y i) t (s i)

def Agree (i₀ : I) (t : I → B) : Prop :=
  ∀ i, ∃ x, (T i).d x = t i - t i₀

theorem move {i : I} {v v' : B} {s₀ : E i} {y₀ : F i}
    (h : Correct (T i) c y₀ v s₀) (x : A) (hx : (T i).d x = v - v') :
    Correct (T i) c y₀ v' (s₀ + (T i).u x) := by
  have h1 : v' = v - (T i).d x := by rw [hx]; abel
  rw [h1]
  refine ⟨by rw [map_sub,(T i).ed,h.1,sub_zero],?_⟩
  rw [map_sub,(T i).vd,map_add,← h.2]
  abel

theorem base_unique (i : I) (m : MonoOne (T i))
    {v v' : B} {s₀ s₁ : E i} {y₀ : F i}
    (h : Correct (T i) c y₀ v s₀) (h' : Correct (T i) c y₀ v' s₁) :
    ∃ x, (T i).d x = v - v' := by
  have hd := difference (T i) h h'
  exact m _ hd.1 ⟨_,hd.2⟩

theorem agree_suffices (i₀ : I) (h : ∀ i, Correct (T i) c (y i) (t i) (s i))
    (a : Agree T i₀ t) : Shared T c y := by
  choose x hx using a
  exact ⟨t i₀,fun i => s i + (T i).u (x i),fun i => move T (h i) (x i) (hx i)⟩

theorem shared_iff (i₀ : I) (hd : ∀ i, (T i).d = (T i₀).d)
    (m : ∀ i, MonoOne (T i)) (h : ∀ i, Correct (T i) c (y i) (t i) (s i)) :
    Shared T c y ↔ Agree T i₀ t := by
  refine ⟨?_,agree_suffices T i₀ h⟩
  rintro ⟨v,s',h'⟩ i
  obtain ⟨x,hx⟩ := base_unique T i (m i) (h i) (h' i)
  obtain ⟨u,hu⟩ := base_unique T i₀ (m i₀) (h i₀) (h' i₀)
  refine ⟨x-u,?_⟩
  rw [map_sub,hx,hd i,hu]
  abel

end DefectLift
