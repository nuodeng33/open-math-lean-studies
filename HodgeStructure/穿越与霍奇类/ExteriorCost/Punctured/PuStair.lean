import PuReduce

noncomputable section
namespace Punctured

inductive Tower (n : ℕ) (C : Page) : Page → Type 1
| floor : Tower n C C
| step {D E : Page} (front : Tower n C D) (edge : Edge n D E) : Tower n C E

variable {n : ℕ} {C D : Page}

def Tower.poles : {D : Page} → Tower n C D → Set D.H
  | _, .floor => ∅
  | _, .step front edge => edge.here front.poles

def Tower.view : {D : Page} → Tower n C D → Pull C D
  | _, .floor => ⟨RingHom.id _,fun h => h⟩
  | _, .step front edge => ⟨edge.f.comp front.view.f,fun h => edge.degree (front.view.degree h)⟩

theorem Tower.one (s : Tower n C D) : s.poles ⊆ D.grade 1 := by
  induction s with
  | floor => exact Set.empty_subset _
  | step _ edge ih => exact edge.one ih

theorem no_poles {v : C.H} (h : v ∈ spans C n ∅) : v = 0 := by
  unfold spans at h
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨_,h,_,_,_⟩ := h
    exact False.elim h
  | zero => rfl
  | add _ _ _ _ a b => rw [a,b,add_zero]
  | neg _ _ a => rw [a,neg_zero]

theorem Tower.clean (s : Tower n C D) {u : C.H} (hu : u ∈ C.grade (n+2))
    (h : s.view.f u ∈ spans D n s.poles) : u = 0 := by
  induction s with
  | floor => exact no_poles h
  | step front edge ih => exact ih (edge.erase front.one (front.view.degree hu) h)

def products (C : Page) (n : ℕ) (S : Set C.H) : AddSubgroup C.H :=
  AddSubgroup.closure { z | ∃ w ∈ AddSubgroup.closure S, ∃ y ∈ C.grade (n+1), z = w*y }

theorem sum_products {S : Set C.H} {u : C.H}
    (h : u ∈ products C n S) : u ∈ spans C n S := by
  unfold products at h
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    exact linear hx hy
  | zero => exact zero_mem _
  | add _ _ _ _ a b => exact add_mem a b
  | neg _ _ a => exact neg_mem a

end Punctured
