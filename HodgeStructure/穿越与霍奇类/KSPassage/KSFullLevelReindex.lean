import KSFullLevelSum

namespace KSLevel
open Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {I J : Type} {A : ℤ → Submodule ℂ M} {B : ℤ → Submodule ℂ N}
  {C : ℤ → Submodule ℂ P} {d e : ℤ}

theorem start {G : I → Weight M} {H : J → Weight N} (q : I → J)
    {T : I → M →+ N} (h : ∀ i, Hom (G i) (H (q i)) d (T i)) :
    Hom (total G) (total H) d (KSLane.start q T) :=
  mapOut (fun i => ((select H (q i)).comp (h i)).equal (add_zero _))

theorem finish {G : J → Weight M} {H : I → Weight N} (q : I → J)
    {T : I → M →+ N} (h : ∀ i, Hom (G (q i)) (H i) d (T i)) :
    Hom (product G) (product H) d (KSLane.endAt q T) :=
  ⟨fun _ _ => funext fun i => (h i).scales _ _,fun _ _ e i => (h i).degree _ _ (e (q i))⟩

theorem direct {G : I → Weight M} {T : I → M →+ M}
    (h : ∀ i, Hom (G i) (G i) d (T i)) :
    Hom (total G) (total G) d (KSLane.total T) :=
  start id h

theorem cartesian {G : I → Weight M} {T : I → M →+ M}
    (h : ∀ i, Hom (G i) (G i) d (T i)) :
    Hom (product G) (product G) d (KSLane.product T) :=
  finish id h

theorem Complex.total {G : I → Weight M} {T : I → M →+ M}
    (h : ∀ i, Complex (G i) (T i)) :
    Complex (KSLevel.total G) (KSLane.total T) :=
  ⟨direct (fun i => (h i).moves),KSLane.separate _ (fun i => (h i).closed)⟩

theorem Complex.product {G : I → Weight M} {T : I → M →+ M}
    (h : ∀ i, Complex (G i) (T i)) :
    Complex (KSLevel.product G) (KSLane.product T) :=
  ⟨cartesian (fun i => (h i).moves),KSLane.coordinate _ (fun i => (h i).closed)⟩

end
end KSLevel