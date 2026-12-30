import KSFullFibreZero

namespace KSFibre
open Filter Topology KSRegular KSSections
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

variable {U W Y : Open} {S : Model M} {T : Model N}
  {A : Weight M} {B : Weight N} {i j : ℤ}

variable {p : V} {u v : V → M}

variable {D : V → M →+ M} {E : V → N →+ N} {F : V → M →+ N}
    (a : KSSections.Complex (simple M) A D)

def cannot (A : Weight M) (D : V → M →+ M) (a : KSSections.Complex S A D)
    (T : Model N) (B : Weight N) (E : V → N →+ N) (F : V → M →+ N) (d : ℤ → ℤ) (p : V) :=
  ∃ i : ℤ, ∃ U : Open, p ∈ U ∧
    ∀ W : Open, W ≤ U → p ∈ W →
      ¬∃ (k : degree W S A i →ₗ[ring W] degree W T B (d i))
         (l : degree W S A (i+1) →ₗ[ring W] degree W T B (d i+1)),
        ∀ x : degree W S A i, ∀ y : W, F y.val (x.val y) =
          E y.val ((k x).val y)+(l (boundary a W i x)).val y

theorem obstruction (d : ℤ → ℤ) (q : KSHit.sees A (D p) (E p) (F p)) :
    cannot A D a T B E F d p := by
  obtain ⟨j,x,h,w,c⟩ := q
  have m (z : V) := (a.graded z).moves.degree j x h
  obtain ⟨U,u,v⟩ := preserves (p:=p) (u:=fun z => D z x)
    (a.analytic.constant p x) m w (simple M) T B (d j+1)
  refine ⟨j,U,u,?_⟩
  intro W le e
  rintro ⟨k,l,s⟩
  let t := const W (simple M) A j ⟨x,h⟩
  have g := s t ⟨p,e⟩
  rw [v W le e (boundary a W j t) (fun _ => rfl) l,add_zero] at g
  exact c ⟨_,g.symm⟩

end
end KSFibre