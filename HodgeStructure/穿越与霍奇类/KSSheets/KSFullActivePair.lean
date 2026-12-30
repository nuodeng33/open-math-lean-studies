import KSFullActiveTwo

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

variable (p : V)

theorem doubleZero (x : Both (R Γ)) (k : product (f p) (g p) x=0) :
    (∃ y, product (f p) (g p) y=x) ↔
      ∀ m ∈ both p, KSKoszul.combined KSGerm.f KSGerm.g (proj m (x 3 3)) := by
  refine ⟨fun q _ h => (near _ h x k).mp q,fun t => ?_⟩
  by_cases r : (both p).Nonempty
  · obtain ⟨m,h⟩ := r
    exact (near _ h _ k).mpr (t _ h)
  exact far _ r _ k

theorem pairAll (x : Both (KSSummand.Small Γ (R Γ))) (k : product (f p) (g p) x=0) :
    (∃ y, product (f p) (g p) y=x) ↔
      ∀ m ∈ both p, KSKoszul.combined KSGerm.f KSGerm.g (proj m (x 3 3).val) := by
  rw [←KSSummand.bothBound _ _ k]
  exact doubleZero p _ (by rw [←KSHomotopy.bothD,k,map_zero])

theorem activePair {m : Γ} (h : m ∈ both p) (x : Both (R Γ)) (k : product (f p) (g p) x=0) :
    ∃ y, x = product (f p) (g p) y + bottom (bottom (inject m (proj m (x 3 3)))) := by
  let a := bottom (bottom (inject m (proj m (x 3 3))))
  have u : product (f p) (g p) a = 0 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [a,bottom,product,D]
  have t : product (f p) (g p) (x-a) = 0 := by rw [productSub,k,u,sub_zero]
  have e : proj m ((x-a) 3 3) = 0 := by
    change proj m (x 3 3 - inject m (proj m (x 3 3))) = 0
    rw [map_sub,right,sub_self]
  obtain ⟨y,r⟩ := (near _ h _ t).mpr (by rw [e]; exact combinedZero _ _)
  exact ⟨y,by rw [r];exact (sub_add_cancel _ _).symm⟩

end
end KSActive