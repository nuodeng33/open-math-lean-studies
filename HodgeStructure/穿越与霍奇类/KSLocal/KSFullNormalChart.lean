import KSFullLines

namespace KSLocal.Chart
variable {T : Type*} [AddCommGroup T]

/-- Every designated pair of equations can itself serve as the
first two coordinates, over any abelian group. -/
def split (i : Fin 6) (v : Chart T) : Chart T :=
   ⟨v.h (crossing i).1,v.h (crossing i).2,v.x,v.other i⟩

def unsplit (i : Fin 6) (v : Chart T) : Chart T :=
  let r := v.x
  let l := v.w
  let s := v.a
  let t := v.b
  ![⟨s,t,l+t,r-t⟩, ⟨s,r-s+l,t,s-l⟩,
    ⟨s,s-r-l,s-r,t⟩, ⟨s,t,s-r,s-l⟩,
    ⟨s,t,s-l,r-t⟩, ⟨s,t,r+t,s-l⟩] i

theorem backwards (i : Fin 6) (v : Chart T) : unsplit i (split i v) = v := by
  cases v
  fin_cases i <;> simp [unsplit,split,other,crossing,h]

theorem forwards (i : Fin 6) (v : Chart T) : split i (unsplit i v) = v := by
  cases v
  fin_cases i <;> simp [unsplit,split,other,crossing,h]

def transverse (i : Fin 6) : Chart T ≃ Chart T :=
   ⟨split i,unsplit i,backwards i,forwards i⟩

theorem atZero (i : Fin 6) (s t : T) : (transverse i).symm ⟨0,0,s,t⟩ = pairs s t i := by
  change unsplit i ⟨0,0,s,t⟩ = _
  fin_cases i <;> simp [unsplit,pairs]

theorem transverseCoordinates (i : Fin 6) (s t : T) :
    let v := (transverse i).symm ⟨0,0,s,t⟩
    v.meets i ∧ v = pairs s t i ∧ v.alternate = secondTable s t i := by
  rw [atZero]
  exact ⟨parameterizes _ _ _,rfl,bothTables _ _ _⟩

end KSLocal.Chart
