import KSFullSummandCommon

namespace KSSummand
open Filter Topology KSUniform
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped Classical
variable {J : Type}

theorem detected (v : R J) (h : v ∈ finite J (R J)) (zero : ∀ j, proj j v = 0) : v=0 := by
  obtain ⟨x,p,rfl⟩ := presents v
  obtain ⟨s,r,k⟩ := (direct p).mp h
  have g : ∀ᶠ z in 𝓝 0, ∀ j ∈ s, x z j=0 := by
    apply (eventually_all_finite r).mpr
    intro j _
    exact (KSGerm.equal (a:=p.one j) (b:=KSGerm.const 0)).mp (zero j)
  apply (equal (h:=p) (k:=constant (0:J → ℂ))).mpr
  filter_upwards [k,g] with z u t
  funext j
  by_cases a : j ∈ s
  · exact t j a
  exact u j a

theorem injective : Function.Injective (coordinate (J:=J)) := by
  intro x y h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply detected _ ((finite J (R J)).sub_mem x.property y.property)
  intro j
  rw [map_sub,←atLabel x j,←atLabel y j,h,sub_self]

def spot (j : J) (a : KSGerm.R) : Small J (R J) :=
  restrict (Set.finite_singleton j) (diag J a)

theorem atSpot (i j : J) (a : KSGerm.R) :
    coordinate (spot i a) j = if j=i then a else 0 := by
  rw [atLabel]
  change proj j (e {i} * diag J a) = _
  rw [map_mul,eLabel,stable]
  by_cases q : j=i <;> simp [q]

theorem surjective : Function.Surjective (coordinate (J:=J)) := by
  intro x
  refine ⟨∑ i ∈ x.support, spot i (x i),?_⟩
  apply Finsupp.ext
  intro j
  change proj j (includeSmall (∑ i ∈ x.support, spot i (x i))) = _
  rw [map_sum,map_sum]
  have h (i : J) : proj j (includeSmall (spot i (x i))) = if j=i then x i else 0 :=
    atSpot i j _
  simp only [h,Finset.sum_ite_eq]
  split
  · rfl
  rename_i k
  exact (Finsupp.notMem_support_iff.mp k).symm

def directSum : Small J (R J) ≃+ (J →₀ KSGerm.R) :=
  AddEquiv.ofBijective coordinate ⟨injective,surjective⟩

end
end KSSummand