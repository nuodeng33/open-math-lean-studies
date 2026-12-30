import KSFullProductOpenSlots

namespace KSProductOpen
open CategoryTheory Opposite KSOctet KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

variable (M N : KSSite.Sheaves) {Ω Ψ : Opened}

def narrower (h : Ω ≤ Ψ) :
    level M N Ψ →ₛₗ[cut h] level M N Ω :=
  descend _ _ _ (fun x y => word M N (drop M false h x) (drop N true h y))
    { add₁ := by intro x y z; rw [map_add]; exact plus _ _ _ _ _
      add₂ := by intro x y z; rw [map_add]; exact KSBalanced.sum _ _ _ _ _
      act₁ := by
        intro r x y
        rw [map_smulₛₗ,natural]
        exact times _ _ _ _ _
      act₂ := by
        intro s x y
        rw [map_smulₛₗ,natural]
        exact KSBalanced.prod _ _ _ _ _ }

theorem narrowWord (h : Ω ≤ Ψ) (x : values M false Ψ) (y : values N true Ψ) :
    narrower M N h (word M N x y)=word M N (drop M false h x) (drop N true h y) :=
  point _ _ _ _ _ x y

theorem narrowSelf (Ω : Opened) (x : level M N Ω) :
    narrower M N (le_refl Ω) x=x := by
  have e : narrower M N (le_refl Ω) =
      (LinearMap.id : level M N Ω →ₗ[functions Ω] level M N Ω) := by
    apply KSBalanced.unique
    intro u v
    change narrower M N _ (word M N u v)=word M N u v
    rw [narrowWord,dropSelf,dropSelf]
  exact LinearMap.congr_fun e x

theorem narrowTwice {Θ : Opened} (h : Ω ≤ Ψ) (k : Ψ ≤ Θ) (x : level M N Θ) :
    narrower M N h (narrower M N k x)=narrower M N (h.trans k) x := by
  let : RingHomCompTriple (cut k) (cut h) (cut (h.trans k)) := ⟨rfl⟩
  have e : (narrower M N h).comp (narrower M N k) = narrower M N (h.trans k) := by
    apply KSBalanced.unique
    intro u v
    change narrower M N h (narrower M N k (word M N u v))=narrower M N _ (word M N u v)
    rw [narrowWord,narrowWord,narrowWord,dropTwice,dropTwice]
  exact LinearMap.congr_fun e x

end
end KSProductOpen