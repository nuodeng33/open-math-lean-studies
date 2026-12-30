import KSFullHitContract

namespace KSHit
open KSKoszul KSSlot
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLevel (Weight Hom)
variable {M N P Q : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
  [AddCommGroup P] [AddCommGroup Q] {I J : Type}
variable {A : Weight M} {D : M →+ M} {E : N →+ N} {F : M →+ N}

open KSLane (out total product into matrix)

theorem incoming {G : I → M →+ M} {u : I → M →+ N} (i : I)
    (a : sees A (G i) E (u i)) :
    sees (KSLevel.total (fun _ => A)) (total G) E (out u) := by
  obtain ⟨k,x,b,c,h⟩ := a
  refine ⟨k,Finsupp.single i x,KSLevel.single _ _ _ b,?_,?_⟩
  · rw [KSLane.totalAt,c,Finsupp.single_zero]
  rw [KSLane.outAt]
  exact h

theorem outgoing {G : I → N →+ N} {u : I → M →+ N} (i : I)
    (a : sees A D (G i) (u i)) :
    sees A D (KSLane.product G) (into u) := by
  obtain ⟨k,x,b,c,h⟩ := a
  refine ⟨k,x,b,c,?_⟩
  rintro ⟨y,e⟩
  exact h ⟨y i,congrFun e i⟩

theorem between {G : I → M →+ M} {L : J → N →+ N} {u : I → J → M →+ N} (i : I) (j : J)
    (a : sees A (G i) (L j) (u i j)) :
    sees (KSLevel.total (fun _ => A)) (total G) (KSLane.product L) (matrix u) :=
  outgoing j (incoming i a)

end
end KSHit