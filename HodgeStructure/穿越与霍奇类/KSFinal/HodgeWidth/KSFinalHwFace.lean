import KSFinalHwWords

namespace KSFinal
namespace HodgeWidth

variable {ι : Type*} {S : Set (Vec ι)}

def lift (x : Vec ι) : RatVec ι := fun i => (x i : ℚ)

def Box (q : RatVec ι) : Prop := ∀ i, -1 ≤ q i ∧ q i ≤ 1
def Known (S : Set (Vec ι)) (q : RatVec ι) : Prop := q ∈ Submodule.span ℚ (lift '' S)
def P (S : Set (Vec ι)) := convexHull ℚ (lift '' S)
def Q (S : Set (Vec ι)) := {q : RatVec ι | Box q ∧ Known S q}

def OnFace (v : Vec ι) (q : RatVec ι) : Prop :=
  ∀ i, (q i = 1 → v i = 1) ∧ (q i = -1 → v i = -1)

def Good (S : Set (Vec ι)) := {q : RatVec ι | q ∈ Q S ∧ ∃ v ∈ S, OnFace v q}

theorem known_letter {s : Vec ι} (h : s ∈ S) : Known S (lift s) :=
  Submodule.subset_span ⟨s,h,rfl⟩

theorem signs_good (h : Signs S) : lift '' S ⊆ Good S := by
  rintro _ ⟨s,hs,rfl⟩
  refine ⟨⟨?_,known_letter hs⟩,s,hs,?_⟩
  · intro i
    rcases h _ hs i with a|a <;> norm_num [lift,a]
  intro i
  rcases h _ hs i with a|a <;> norm_num [lift,a]

theorem good_convex (S : Set (Vec ι)) : Convex ℚ (Good S) := by
  rintro x ⟨⟨bx,sx⟩,u,hu,ux⟩ y ⟨⟨by',sy⟩,v,hv,vy⟩ a b ha hb tot
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i
    obtain ⟨hx,kx⟩ := bx i
    obtain ⟨hy,ky⟩ := by' i
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    constructor
    · linarith [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb]
    · linarith [mul_le_mul_of_nonneg_left kx ha,mul_le_mul_of_nonneg_left ky hb]
  · let L := Submodule.span ℚ (lift '' S)
    exact L.add_mem (L.smul_mem a sx) (L.smul_mem b sy)
  rcases ha.eq_or_lt with zero | pos
  · have ea : a = 0 := zero.symm
    have eb : b = 1 := by linarith
    exact ⟨v,hv,by simpa [ea,eb] using vy⟩
  refine ⟨u,hu,fun i => ?_⟩
  obtain ⟨hx,kx⟩ := bx i
  obtain ⟨hy,ky⟩ := by' i
  obtain ⟨f,g⟩ := ux i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  constructor
  · intro e
    apply f
    by_contra ne
    linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne kx ne) pos,
      mul_le_mul_of_nonneg_left ky hb]
  intro e
  apply g
  by_contra ne
  linarith [mul_lt_mul_of_pos_left (lt_of_le_of_ne hx (Ne.symm ne)) pos,
    mul_le_mul_of_nonneg_left hy hb]

theorem face_witness (h : Signs S) {q : RatVec ι} (hq : q ∈ P S) :
    ∃ v ∈ S, OnFace v q :=
  (convexHull_min (signs_good h) (good_convex S) hq).2

theorem inside (h : Signs S) : P S ⊆ Q S :=
  fun _ hq => (convexHull_min (signs_good h) (good_convex S) hq).1

end HodgeWidth
end KSFinal
