import KSFullSummandFinite

namespace KSSummand
open Filter Topology KSUniform
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped Classical
variable {J : Type}

/-- Finite support in the family germ requires one common open set. -/
theorem criterion {x : KSGerm.V → J → ℂ} (h : uniform x) (s : Set J) :
    e s * mk h = mk h ↔
    ∀ᶠ z in 𝓝 0, ∀ j, j ∉ s → x z j = 0 := by
  rw [e,←mk_mul,equal]
  constructor
  · intro p
    filter_upwards [p] with z r j u
    simpa [indicator,u] using (congrFun r j).symm
  intro p
  filter_upwards [p] with z r
  funext j
  by_cases k : j ∈ s
  · simp [indicator,k]
  simp [indicator,k,r j k]

theorem direct {x : KSGerm.V → J → ℂ} (h : uniform x) :
    mk h ∈ finite J (R J) ↔
      ∃ s : Set J, s.Finite ∧ ∀ᶠ z in 𝓝 0, ∀ j, j ∉ s → x z j = 0 :=
  exists_congr fun s => and_congr Iff.rfl (criterion h s)

theorem eLabel (s : Set J) (j : J) :
    proj j (e s) = if j ∈ s then 1 else 0 := by
  change KSGerm.mk (KSGerm.const (indicator s j)) = _
  by_cases p : j ∈ s <;> simp [p,indicator,KSGerm.mk_one,KSGerm.mk_zero]

theorem whereFinite (x : Small J (R J)) :
    (Function.support (fun j => proj j x.val)).Finite := by
  obtain ⟨s,h,t⟩ := x.property
  apply h.subset
  intro j k
  by_contra v
  have a := congrArg (proj j) (show e s * x.val = x.val from t)
  rw [map_mul,eLabel,ite_eq_right v,zero_mul] at a
  exact k a.symm

def coordinate : Small J (R J) →+ (J →₀ KSGerm.R) where
  toFun x := Finsupp.ofSupportFinite (fun j => proj j x.val) (whereFinite x)
  map_zero' := Finsupp.ext fun j => map_zero (proj j)
  map_add' x y := Finsupp.ext fun j => map_add (proj j) x.val y.val

theorem atLabel (x : Small J (R J)) (j : J) : coordinate x j = proj j x.val := rfl

end
end KSSummand