import KSFinalUsLetters

namespace KSFinal
namespace UniversalSource

open HodgeWidth

variable {ι κ α : Type*}

def blocks (g : ι → κ) : Submodule ℚ (RatVec ι) where
  carrier := {x | ∀ i j, g i = g j → x i = x j}
  add_mem' hx hy i j h := by simp only [Pi.add_apply, hx i j h,hy i j h]
  zero_mem' _ _ _ := rfl
  smul_mem' a _ hx i j h := by simp only [Pi.smul_apply,hx i j h]

theorem decomposition {g : ι → κ} {S : Set (Vec ι)} {x : Vec ι} :
    x ∈ complete S (blocks g) ↔
    x ∈ cube ι ∧ ∃ y : RatVec ι, Known S y ∧
      ∀ i j, g i = g j → (x i:ℚ) - x j = y i - y j := by
  constructor
  · intro h
    obtain ⟨y,hy,z,hz,e⟩ := Submodule.mem_sup.mp h.2
    refine ⟨h.1,y,hy,?_⟩
    intro i j h
    have ei : y i + z i = (x i:ℚ) := congrFun e i
    have ej : y j + z j = (x j:ℚ) := congrFun e j
    linarith [show z i = z j from hz i j h]
  rintro ⟨h,y,hy,e⟩
  refine ⟨h,Submodule.mem_sup.mpr ⟨y,hy,lift x-y,?_,by abel⟩⟩
  intro i j hij
  simp only [Pi.sub_apply,lift]
  linarith [e i j hij]

/-- A normalized coroot is read by two tests in the same block whose
unscaled difference is twice that coroot. No extra divisibility assumption. -/
theorem integral_coroot {x : Vec ι} (h : x ∈ cube ι) (i j : ι) (a : ℚ)
    (e : (x i:ℚ) - x j = 2*a) :
    ∃ k : ℤ, -1 ≤ k ∧ k ≤ 1 ∧ (k:ℚ) = a := by
  rcases h i with p|p <;> rcases h j with q|q <;> rw [p,q] at e
  · exact ⟨0,by decide,by decide,by push_cast at e ⊢; linarith⟩
  · exact ⟨1,by decide,by decide,by push_cast at e ⊢; linarith⟩
  · exact ⟨-1,by decide,by decide,by push_cast at e ⊢; linarith⟩
  exact ⟨0,by decide,by decide,by push_cast at e ⊢; linarith⟩

theorem all_coroots {g : ι → κ} {S : Set (Vec ι)} {x : Vec ι}
    (h : x ∈ complete S (blocks g))
    (i j : α → ι) (same : ∀ a, g (i a) = g (j a)) :
    ∃ y : RatVec ι, Known S y ∧ (∀ l r, g l = g r → (x l:ℚ) - x r = y l - y r) ∧
      ∃ z : α → ℤ, ∀ a, -1 ≤ z a ∧ z a ≤ 1 ∧
        (z a:ℚ) = (y (i a) - y (j a)) / 2 := by
  obtain ⟨hx,y,hy,t⟩ := decomposition.mp h
  refine ⟨y,hy,t,?_⟩
  have eq (a : α) : (x (i a):ℚ) - x (j a) = 2*((y (i a) - y (j a))/2) := by
    rw [t _ _ (same a)]
    ring
  choose z hz using fun a => integral_coroot hx _ _ _ (eq a)
  exact ⟨z,hz⟩

end UniversalSource
end KSFinal
