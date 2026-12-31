import DefectLiftSolve

namespace DefectLift

variable {A B C D E F G : Type*}
  [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
  [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]

variable (T : Diagram A B C D E F G)

def Rigid : Prop :=
  ∀ t z, T.e t = 0 → T.a z = T.v t → ∃! x, T.d x = t ∧ T.u x = z

theorem rigid_of_comparison (u : MonoOne T) (o : OntoZero T)
    (m : MonoZero T) : Rigid T := by
  intro t z ht hz
  obtain ⟨x,hx⟩ := u t ht ⟨z,hz⟩
  obtain ⟨x',hd,hu⟩ := o (z - T.u x) (by rw [map_sub,hz,← T.vd,hx,sub_self])
  have d : T.d (x+x') = t := by rw [map_add,hx,hd,add_zero]
  have r : T.u (x+x') = z := by rw [map_add,hu]; abel
  refine ⟨x+x',⟨d,r⟩,?_⟩
  rintro y ⟨q,p⟩
  exact sub_eq_zero.mp (m (y-(x+x'))
    (by rw [map_sub,q,d,sub_self]) (by rw [map_sub,p,r,sub_self]))

theorem comparison_of_rigid (r : Rigid T) :
    MonoOne T ∧ OntoZero T ∧ MonoZero T := by
  refine ⟨?_,?_,?_⟩
  · rintro t ht ⟨z,hz⟩
    obtain ⟨x,hx,_⟩ := r t z ht hz
    exact ⟨x,hx.1⟩
  · intro z hz
    exact (r 0 z (map_zero _) (by rw [hz,map_zero])).exists
  · intro x hd hu
    exact (r 0 0 (map_zero _) (by rw [map_zero,map_zero])).unique
      ⟨hd,hu⟩ ⟨map_zero _,map_zero _⟩

theorem gauge_iff : UniqueGauge T ↔ Rigid T := by
  constructor
  · intro g t z ht hz
    have a : Correct T 0 (T.v t) t 0 :=
      ⟨ht,by rw [map_zero,add_zero]⟩
    have b : Correct T 0 (T.v t) 0 z :=
      ⟨map_zero _,by rw [map_zero,zero_add,hz]⟩
    simpa only [sub_zero] using g 0 (T.v t) t 0 0 z a b
  · intro r _ _ t s t' s' a b
    have h := difference T a b
    exact r (t-t') (s'-s) h.1 h.2

theorem exact_descent :
    Solves T ∧ UniqueGauge T ↔
    (MonoTwo T ∧ OntoOne T) ∧ MonoOne T ∧ OntoZero T ∧ MonoZero T := by
  rw [solves_iff,gauge_iff]
  exact and_congr_right fun _ =>
    ⟨comparison_of_rigid T,fun h => rigid_of_comparison T h.1 h.2.1 h.2.2⟩

end DefectLift
