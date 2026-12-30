import KSFullProductOpenMapping

namespace KSProductOpen
open CategoryTheory Opposite KSOctet KSBalanced
open scoped Matrix Manifold ContDiff
noncomputable section

variable (M N : KSSite.Sheaves) {Ω Ψ : Opened}

variable {M N} {M' N' : KSSite.Sheaves} (f : M ⟶ M') (g : N ⟶ N')

theorem commutes (h : Ω ≤ Ψ) (x : level M N Ψ) :
    transport f g Ω (narrower M N h x)=narrower M' N' h (transport f g Ψ x) := by
  have e : (transport f g Ω).comp (narrower M N h)=
      (narrower M' N' h).comp (transport f g Ψ) := by
    apply KSBalanced.unique
    intro u v
    change transport f g Ω (narrower M N h (word M N u v))=
      narrower M' N' h (transport f g Ψ (word M N u v))
    rw [narrowWord,transportWord,transportWord,narrowWord,dropApply,dropApply]
  exact LinearMap.congr_fun e x

def arrow : presheaf M N ⟶ presheaf M' N' where
  app O := by
    let w := ModuleCat.ofHom (R:=↥(functions (unop O)))
      (X:=level M N (unop O)) (Y:=level M' N' (unop O)) (transport f g (unop O))
    exact w
  naturality := by
    intro O P h
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun x => commutes f g h.unop.le x

def act : sheaf M N ⟶ sheaf M' N' := sheafify.map (arrow f g)

end
end KSProductOpen