import PuLayer

noncomputable section
namespace Punctured

variable {n : ℕ} {C D : Page} (e : Edge n C D)

theorem Edge.separate {u v : C.H} (hu : u ∈ C.grade (n+2)) (hv : v ∈ C.grade (n+1))
    (h : e.f u + e.pole * e.f v = 0) : u = 0 ∧ v = 0 := by
  have g := congrArg e.res h
  rw [map_add, e.rout hu, zero_add, e.delta hv, map_zero] at g
  have z := e.inj hv g
  rw [z, map_zero, mul_zero, add_zero] at h
  exact ⟨e.full hu h,z⟩

def spans (C : Page) (n : ℕ) (S : Set C.H) : AddSubgroup C.H :=
  AddSubgroup.closure { z | ∃ w ∈ S, ∃ y ∈ C.grade (n+1), z = w * y }

theorem hits {w y : C.H} {S : Set C.H} (hw : w ∈ S) (hy : y ∈ C.grade (n+1)) :
    w * y ∈ spans C n S :=
  AddSubgroup.subset_closure ⟨w,hw,y,hy,rfl⟩

theorem linear {w y : C.H} {S : Set C.H} (hw : w ∈ AddSubgroup.closure S)
    (hy : y ∈ C.grade (n+1)) : w * y ∈ spans C n S := by
  induction hw using AddSubgroup.closure_induction with
  | mem _ h => exact hits h hy
  | zero => rw [zero_mul]; exact zero_mem _
  | add _ _ _ _ a b => rw [add_mul]; exact add_mem a b
  | neg _ _ a => rw [neg_mul]; exact neg_mem a

theorem spans_grade {S : Set C.H} (one : S ⊆ C.grade 1) {u : C.H}
    (hu : u ∈ spans C n S) : u ∈ C.grade (n+2) := by
  unfold spans at hu
  induction hu using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    rw [show n+2=1+(n+1) by omega]
    exact C.cup (one hx) hy
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | neg _ _ a => exact neg_mem a

def Edge.here (S : Set C.H) : Set D.H := insert e.pole (e.f '' S)

theorem Edge.one {S : Set C.H} (one : S ⊆ C.grade 1) : e.here S ⊆ D.grade 1 := by
  rintro _ (rfl | ⟨a,ha,rfl⟩)
  · exact e.tone
  · exact e.degree (one ha)

end Punctured
