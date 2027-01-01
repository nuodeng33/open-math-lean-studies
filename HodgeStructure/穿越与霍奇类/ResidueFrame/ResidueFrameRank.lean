import ResidueFrameQueue

namespace ResidueFrame

variable {V : Type*} [AddCommGroup V] {N : V →+ V} {e : ℕ}

def follow (D E : V →+ V) := ∀ x, E x=0 → ∃ y, D y=x

def boundary (D E : V →+ V) := ∀ x, E (D x)=0

def onFront (f : V →+ V) (D : Ser V →+ Ser V) :=
  (∀ x, D (shift x)=shift (D x)) ∧ (∀ x, D x 0=f (x 0))

variable {D E : Ser V →+ Ser V} {f g : V →+ V}

theorem first_step (hd : onFront f D) (he : onFront g E)
    (hg : follow f g) (bh : boundary D E) {x : Ser V} (hx : E x=0) :
    ∃ y, ∃ z, E z=0 ∧ x=D (unitAt y)+shift z := by
  have a : g (x 0)=0 := (he.2 x).symm.trans (congrFun hx 0)
  obtain ⟨y,hy⟩ := hg _ a
  let r := x-D (unitAt y)
  have eq : r 0=0 := by
    simp [r,hd.2,unitAt,hy]
  have e : r=shift (dropFirst r) := by
    have a := const_shift r 0 eq
    have b : unitAt (0:V)=0 := by ext i; cases i <;> rfl
    rwa [b,zero_add] at a
  refine ⟨y,dropFirst r,shift_inj ?_,?_⟩
  · rw [← he.1,← e]
    have h : shift (0 : Ser V)=0 := by ext i; cases i <;> rfl
    rw [h,show r = x-D (unitAt y) from rfl,map_sub,hx,bh,sub_zero]
  · rw [← e]
    unfold r
    abel

def seriesSolution {A : Type*} (f : A → V) (g : A → A) (x : A) : Ser V :=
  fun i => f (g^[i] x)

theorem fold_series {A : Type*} (f : A → V) (g : A → A) (x : A) :
    seriesSolution f g x=unitAt (f x)+shift (seriesSolution f g (g x)) := by
  ext i
  cases i with
  | zero => simp [seriesSolution,shift,unitAt]
  | succ i =>
    simp only [seriesSolution,Pi.add_apply,unitAt,shift,zero_add,Function.iterate_succ_apply]

end ResidueFrame
