import KSFullActiveExact

namespace KSActive
open KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSSeed (Period)
open KSDeck (Γ)
variable {J : Type} {A B : Type} [CommRing A] [CommRing B]

open KSSummand (Small spot)

theorem spanSingle (p : V) (b : Bool) (m : Period) (u : KSGerm.R) :
    ∃ x : Box (Small Period (R Period)), D (singlePair p b) x=0 ∧
      proj m (x 3).val = u :=
  ⟨bottom (spot m u),restrictClosed _ _,right _ _⟩

theorem spanPair (p : V) (m : Γ) (u : KSGerm.R) :
    ∃ x : Both (Small Γ (R Γ)), product (f p) (g p) x=0 ∧
      proj m (x 3 3).val = u := by
  refine ⟨bottom (bottom (spot m u)),?_,right _ _⟩
  funext i j
  fin_cases i <;> fin_cases j <;> simp [bottom,product,D]

theorem nonzeroSingle (p : V) (b : Bool) (k : Fin 6) :
    KSReframe.simple k b (KSDeck.planeMap k p) ↔
      ∃ x : Box (Small Period (R Period)), D (singlePair p b) x=0 ∧
        ¬∃ y, D (singlePair p b) y=x := by
  rw [←onto]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨x,t,e⟩ := spanSingle p b m 1
    refine ⟨x,t,fun q => ?_⟩
    have a := (oneAll _ _ x t).mp q m h
    rw [e,current,KSGerm.ker _ _ (KSUnary.differs b),map_one] at a
    exact one_ne_zero a
  rintro ⟨x,h,e⟩
  by_contra t
  exact e (away _ _ t x h)

theorem nonzeroPair (p : V) (k : Fin 6) :
    KSDeck.planeMap k p ∈ KSDeck.surface k ↔
      ∃ x : Both (Small Γ (R Γ)), product (f p) (g p) x=0 ∧
        ¬∃ y, product (f p) (g p) y=x := by
  rw [←joint]
  constructor
  · rintro ⟨m,h⟩
    obtain ⟨x,t,e⟩ := spanPair p m 1
    refine ⟨x,t,fun q => ?_⟩
    have a := (pairAll _ x t).mp q m h
    rw [e,←KSGerm.allIdeal,map_one] at a
    exact one_ne_zero a
  rintro ⟨x,h,e⟩
  by_contra t
  exact e (far _ t x h)

end
end KSActive