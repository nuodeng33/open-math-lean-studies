import KSFullChannelLevels

namespace KSChannel
open KSWeighted KSSlot KSRidge
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLevel (Hom Weight)
open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (move coords)
open KSPlane (reset)
open KSBlock (label oneD doubleD defaultD)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
variable (s t : Fin 6) (b : Bool) (z : V)

open KSKoszul (Box)
open KSUnary (Word)
open KSRecode (focused)
open KSBlock (reduces emits receives inserts)

theorem reduce {u : Γ → Word → Box X} (p : ∀ m, focused (u m)) :
    Hom beginAt (input X) 1 (KSLane.start (label (!b)) (reduces z b u)) :=
  KSLevel.start _ (fun m => KSRadial.head _ _ (p m))

theorem emit {u : Γ → Word → Box (X →ₗ[ℂ] Y)} (p : ∀ m, focused (u m)) :
    Hom (input X) (mid Y) 1 (KSLane.out (emits z b u)) :=
  KSLevel.mapOut (fun i => KSRadial.out _ (p (KSBlock.index b i)))

theorem receive {u : Γ → Word → Box (X →ₗ[ℂ] Y)} (p : ∀ m, focused (u m)) :
    Hom (mid X) (output Y) 1
      ((KSLane.into (receives z b u)).comp (KSRecode.switch s t)) := by
  have h : Hom (mid X) (output Y) 1 (KSLane.into (receives z b u)) :=
    KSLevel.mapIn (fun i => KSRadial.into _ (p (KSBlock.index b i)))
  exact (h.comp (recodes s t _)).equal (zero_add _)

theorem insert {u : Γ → Word → Box (X →ₗ[ℂ] ℂ)} (p : ∀ m, focused (u m)) :
    Hom (output X) endAt 1 (KSLane.endAt (label b) (inserts z b u)) :=
  KSLevel.finish _ (fun m => KSRadial.tail _ _ (p m))

def degree (L : Diagram X Y Z) :=
  (∀ i z, Hom beginAt (input X) 1 (L.a i z)) ∧
  (∀ p i z, Hom (input X) (mid Y) 1 (L.b p i z)) ∧
  (∀ p j z, Hom (mid Y) (output Z) 1 (L.c p j z)) ∧
  (∀ j z, Hom (output Z) endAt 1 (L.d j z))

theorem pairs {L : Diagram X Y Z} (h : degree L) :
    (∀ p i, Hom beginAt (mid Y) 2 (L.start p i z)) ∧
    (∀ i j p, Hom (input X) (output Z) 2 (L.path i j p z)) ∧
    (∀ p j, Hom (mid Y) endAt 2 (L.close p j z)) := by
  obtain ⟨u,v,w,r⟩ := h
  exact ⟨fun p i => ((v p i z).comp (u i z)).equal (by decide),
    fun i j p => ((w p j z).comp (v p i z)).equal (by decide),
    fun p j => ((r j z).comp (w p j z)).equal (by decide)⟩

end
end KSChannel