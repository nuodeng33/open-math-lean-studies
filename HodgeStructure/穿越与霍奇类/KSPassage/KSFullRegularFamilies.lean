import KSFullRegularTests

namespace KSRegular
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

variable {F : I → V → M →+ N}

theorem out (h : ∀ i, localMap (F i)) :
    localMap (fun z => KSLane.out (fun i => F i z)) := by
  apply extension
  · intro z r x
    have e : x = ∑ i ∈ x.support,Finsupp.single i (x i) := (Finsupp.sum_single x).symm
    rw [e,Finset.smul_sum,map_sum,map_sum,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finsupp.smul_single,KSLane.outAt,KSLane.outAt,(h i).scales]
  intro p i x
  simp only [KSLane.outAt]
  exact (h i).constant p x

theorem start (q : I → J) (h : ∀ i, localMap (F i)) :
    localMap (fun z => KSLane.start q (fun i => F i z)) := by
  exact out (F:=fun i z => (Finsupp.singleAddHom (q i)).comp (F i z))
    (fun i => (fixed (M:=N) (N:=J →₀ N) (Finsupp.singleAddHom (q i))
      (fun r x => (Finsupp.smul_single r (q i) x).symm)).comp
      (h i))

theorem into (h : ∀ i, localMap (F i)) :
    Morph (simple M) (each I N) (fun z => KSLane.into (fun i => F i z)) :=
  ⟨fun z r x => funext fun i => (h i).scales z r x,
    fun v i => (h i).sends v⟩

theorem finish (q : I → J) (h : ∀ i, localMap (F i)) :
    Morph (each J M) (each I N) (fun z => KSLane.endAt q (fun i => F i z)) :=
  ⟨fun z r x => funext fun i => (h i).scales z r (x (q i)),
    fun v i => (h i).sends (v (q i))⟩

theorem matrix {T : I → J → V → M →+ N} (h : ∀ i j, localMap (T i j)) :
    Morph (simple (I →₀ M)) (each J N) (fun z => KSLane.matrix (fun i j => T i j z)) :=
  into (F:=fun j z => KSLane.out (fun i => T i j z))
    (fun j => out (F:=fun i z => T i j z) fun i => h i j)

end
end KSRegular