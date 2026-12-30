import KSFullGermPrincipal

namespace KSGerm
open Filter Topology
open scoped ContDiff
noncomputable section

open KSKoszul

def normal := (rho 2 3).comp (rho 0 1)

theorem vanishes :
    normal (X 0) = 0 ∧ normal (X 1) = 0 ∧ normal (X 2) = 0 ∧ normal (X 3) = 0 := by
  simp only [normal,rho,RingHom.comp_apply,drop,map_zero,
    keep (show (1:I) ≠ 0 by decide),keep (show (2:I) ≠ 0 by decide),
    keep (show (3:I) ≠ 0 by decide),keep (show (2:I) ≠ 1 by decide),
    keep (show (3:I) ≠ 1 by decide),keep (show (3:I) ≠ 2 by decide),and_self]

theorem spectator (i : I) (h : 4 ≤ i.val) : normal (X i) = X i := by
  simp only [normal,rho,RingHom.comp_apply,keep (show i ≠ 0 by intro p;subst i;norm_num at h),
    keep (show i ≠ 1 by intro p;subst i;norm_num at h),keep (show i ≠ 2 by intro p;subst i;norm_num at h),keep (show i ≠ 3 by intro p;subst i;norm_num at h)]

theorem allIdeal (p : R) : normal p = 0 ↔ combined f g p := by
  constructor
  · intro h
    obtain ⟨a,b,e⟩ := (ker 2 3 (by decide) _).mpr (show rho 2 3 (rho 0 1 p) = 0 from h)
    obtain ⟨c,d,k⟩ := retract 0 1 p
    refine ⟨a,b,c,d,?_⟩
    change p=X 2*a+X 3*b+X 0*c+X 1*d
    change rho 0 1 p=X 2*a+X 3*b at e
    change p-rho 0 1 p=X 0*c+X 1*d at k
    rw [←e,add_assoc,←k,add_sub_cancel]
  rintro ⟨a,b,c,d,h⟩
  change p=X 2*a+X 3*b+X 0*c+X 1*d at h
  obtain ⟨r,s,t,u⟩ := vanishes
  simp [h,map_add,map_mul,r,s,t,u]

def support : Support f g R := ⟨normal,allIdeal⟩

def domain : KSLocal.Domain where
  R := R
  ring := inferInstance
  f := f
  g := g
  regular := sequence

def spectators : V →L[ℂ] V :=
  (clip 0).comp ((clip 1).comp ((clip 2).comp (clip 3)))

theorem localNormal {w : V → ℂ} (h : good w) :
    support.π (mk h) = mk (comp h spectators) := rfl

theorem localCoordinates (x : V) :
    spectators x = ![0,0,0,0,x 4,x 5,x 6,x 7] := by
  funext i
  fin_cases i <;> simp [spectators,clipEq,unitVector]

end
end KSGerm