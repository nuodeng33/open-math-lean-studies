import KSFullIsolateSection

namespace KSIsolate
open CategoryTheory Opposite Filter Topology KSProjection KSPieces
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPresent (staysOut)
open scoped Classical
variable {I : Type} {H : Set V} {C : I → Set V} {k : Fin 6} {p : V}

open KSNative (Native)
open KSBundle (Bundle sections geometric)
open KSInvariant (functions)
open scoped KSRestrict KSSite
variable {W : Type} [AddCommGroup W] [Module ℂ W] {G : KSTranslate.Transport W}
    {Ω : Domain} {H' : Set V}

variable (k : Fin 6) (b : Bundle G)

def value (Ω : Domain) (x : sections k H b Ω) (z : above k Ω) :
    (geometric k H b ⟶ geometric k H' b) →+ W where
  toFun f := ((f.val.app (op Ω)) x : sections k H' b Ω).val z
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ext {f g : geometric k H b ⟶ geometric k H' b}
    (u : ∀ Ω x z, value k b Ω x z f=value k b Ω x z g) : f=g := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro O
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact funext (u (unop O) x)

variable (e : Pieces H C) (i j : I)

theorem same : injection k e b i ≫ projection k e b i=𝟙 _ := by
  apply ext
  intro Ω x z
  change mask (C i) x.val z=x.val z
  by_cases m : z.val ∈ C i
  · exact ite_eq_left m
  exact (ite_eq_right m).trans (x.property.vanishes z m).symm

theorem different (n : i≠j) : injection k e b i ≫ projection k e b j=0 := by
  apply ext
  intro Ω x z
  change mask (C j) x.val z=0
  by_cases m : z.val ∈ C j
  · exact (ite_eq_left m).trans (x.property.vanishes z fun y => n (e.disjoint y m))
  exact ite_eq_right m

theorem complete [Fintype I] :
    ∑ i, projection k e b i ≫ injection k e b i=𝟙 _ := by
  apply ext
  intro Ω x z
  rw [map_sum]
  change ∑ i, mask (C i) x.val z=x.val z
  by_cases h : z.val ∈ H
  · obtain ⟨j,m⟩ := (e.total z.val).mp h
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · exact ite_eq_left m
    intro l _ w
    exact ite_eq_right fun t => w (e.disjoint t m)
  rw [x.property.vanishes z h]
  exact Finset.sum_eq_zero fun i _ => ite_eq_right fun a => h (included e i a)

end
end KSIsolate