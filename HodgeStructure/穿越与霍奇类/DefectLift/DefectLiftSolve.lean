import DefectLiftData

namespace DefectLift

variable {A B C D E F G : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]

variable (T : Diagram A B C D E F G)

theorem correction (m : MonoTwo T) (o : OntoOne T) : Solves T := by
  intro c y hc
  obtain ⟨t,ht⟩ := m c hc.1 ⟨y,hc.2⟩
  have k : T.b (y - T.v t) = 0 := by
    rw [map_sub,← T.we,ht,hc.2,sub_self]
  obtain ⟨t',s,g,h⟩ := o (y-T.v t) k
  refine ⟨t+t',s,by rw [map_add,ht,g,add_zero],?_⟩
  rw [map_add,add_assoc,h]
  abel

theorem induces_two (m : Solves T) : MonoTwo T := by
  rintro c hc ⟨y,hy⟩
  obtain ⟨t,s,g⟩ := m c y ⟨hc,hy⟩
  exact ⟨t,g.1⟩

theorem induces_one (m : Solves T) : OntoOne T := by
  intro y hy
  obtain ⟨t,s,g⟩ := m 0 y ⟨map_zero _,by rw [hy,map_zero]⟩
  exact ⟨t,s,g.1,g.2⟩

theorem solves_iff : Solves T ↔ MonoTwo T ∧ OntoOne T :=
  ⟨fun m => ⟨induces_two T m, induces_one T m⟩, fun m => correction T m.1 m.2⟩

theorem correction_iff (m : Solves T) (c : C) (y : F) :
    (∃ t s, Correct T c y t s) ↔ Closed T c y :=
  ⟨by rintro ⟨_,_,a⟩; exact compatible T a, m c y⟩

theorem difference {c : C} {y : F} {t t' : B} {s s' : E}
    (a : Correct T c y t s) (b : Correct T c y t' s') :
    T.e (t - t') = 0 ∧ T.a (s' - s) = T.v (t - t') := by
  refine ⟨by rw [map_sub,a.1,b.1,sub_self],?_⟩
  have h := a.2.trans b.2.symm
  rw [map_sub,map_sub]
  calc
    _ = T.v t' + T.a s' - (T.v t' + T.a s) := by abel
    _ = _ := by rw [← h]; abel

end DefectLift
