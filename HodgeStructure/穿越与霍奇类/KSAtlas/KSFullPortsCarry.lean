import KSFullPortsRecord

namespace KSPorts
open KSLane KSRecode
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (move)
open KSBlock (oneD defaultD)
open KSArrow (slotAt)
variable {A B M N : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup M] [AddCommGroup N]

open KSPlane (grid Lift nerve)
variable {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    {U : KSDeck.System X} {P Q : (grid X).Total}
    {D : V → A →+ A} {E : V → B →+ B} {K : V → Prop}
    {F G : V → A →+ B} {H : V → (grid X).Total → A →+ B}

theorem carry (p : verified (U:=U) P Q D E K F G H)
    (π : V → V) (D₀ : V → M →+ M) (E₀ : V → N →+ N)
    (u : M →+ A) (r : A →+ M) (v : B →+ N) (q : N →+ B)
    (a : ∀ z, Admissible (D₀ z) (D (π z)) u r)
    (b : ∀ z, Admissible (E (π z)) (E₀ z) v q) :
    verified (U:=U) P Q D₀ E₀ (fun z => K (π z)) (fun z => across u v (F (π z)))
      (fun z => across u v (G (π z))) (fun z l => across u v (H (π z) l)) := by
  constructor
  · intro z e
    obtain ⟨l,d⟩ := p.1 (π z) e
    exact ⟨witness (a z) (b z) l,witness (a z) (b z) d⟩
  obtain ⟨J,w,s,t⟩ := p.2
  exact ⟨J,w,s,fun z => shifted (a z).law (b z).law (t (π z))⟩

theorem relabel (p : verified (U:=U) P Q D E K F G H)
    (f g : V → A →+ B) (h : ∀ z, f z = F z) (k : ∀ z, g z = G z) :
    verified (U:=U) P Q D E K f g H := by
  rw [funext h,funext k]
  exact p

end
end KSPorts