import KSFullRealignContraction

namespace KSPorted
open CategoryTheory KSSite KSDown KSRealign
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSRegular (Model)
open TopologicalSpace (Opens)
open KSTranslate (Transport intertwines)
open KSLevel (Weight)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {S : Model M} {T : Model N} {U : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {X : V → M →+ M} {Y : V → N →+ N} {F : Transport M} {G : Transport N}
    {i j d : ℤ}

open KSTurning (Twist)
variable (L : Twist) (l : stable S) (s : stable T) (w : stable U)
variable (k : Fin 6) (a : Stage S A X F) (b : Stage T B Y G)

open CochainComplex.HomComplex DerivedCategory
variable {Z : V → P →+ P} {H : Transport P}
    (c : Stage U C Z H) {f : V → M →+ N} {g : V → N →+ P}
    (m : KSSections.Map S T A B 1 f) (n : intertwines F G f)
    (e : ∀ z, KSLane.signed (X z) (Y z) (f z))
    (r : KSSections.Map T U B C 1 g) (t : intertwines G H g)
    (v : ∀ z, KSLane.signed (Y z) (Z z) (g z))

variable {N' : Type} [AddCommGroup N'] [Module ℂ N']
    {T' : Model N'} {B' : Weight N'} {Y' : V → N' →+ N'} {G' : Transport N'}
    (s' : stable T') (b' : Stage T' B' Y' G') {f' : V → M →+ N'} {g' : V → N' →+ P}
    (m' : KSSections.Map S T' A B' 1 f') (n' : intertwines F G' f')
    (e' : ∀ z, KSLane.signed (X z) (Y' z) (f' z))
    (r' : KSSections.Map T' U B' C 1 g') (t' : intertwines G' H g')
    (v' : ∀ z, KSLane.signed (Y' z) (Z z) (g' z))


def edge : ShiftedHom (Q.obj (object k (stage L l a))) (Q.obj (object k (stage L s b))) 1 :=
  KSWorld.edge k (stage L l a) (stage L s b) (KSRealign.arrow L.axis l s m)
    (inter L n m.regular.scales) (fun z => e (L.axis.f z))

def path : ShiftedHom (Q.obj (object k (stage L l a))) (Q.obj (object k (stage L w c))) 2 :=
  ShiftedHom.comp (edge L l s k a b m n e) (edge L s w k b c r t v) (by decide)

include l w in
omit [Module ℂ N] [Module ℂ N'] in
theorem homotopy
    (q : KSNetwork.pair S U A C X Z F H
      (fun z => (g z).comp (f z)) (fun z => (g' z).comp (f' z))) :
    KSNetwork.pair S U A C (X ∘ L.axis.f) (Z ∘ L.axis.f) (twist L F) (twist L H)
      (fun z => (g (L.axis.f z)).comp (f (L.axis.f z)))
      (fun z => (g' (L.axis.f z)).comp (f' (L.axis.f z))) := by
  obtain ⟨d,h,y,o⟩ := q
  exact ⟨d ∘ L.axis.f,KSRealign.arrow L.axis l w h,inter L y h.regular.scales,fun z => o (L.axis.f z)⟩

theorem same
    (q : KSNetwork.pair S U A C X Z F H
      (fun z => (g z).comp (f z)) (fun z => (g' z).comp (f' z))) :
    path L l s w k a b c m n e r t v=path L l s' w k a b' c m' n' e' r' t' v' := by
  have p := homotopy L l w q
  exact KSWorld.same k (stage L l a) (stage L s b) (stage L w c)
    (KSRealign.arrow L.axis l s m) (inter L n m.regular.scales) (fun z => e _)
    (KSRealign.arrow L.axis s w r) (inter L t r.regular.scales) (fun z => v _)
    (stage L s' b') (KSRealign.arrow L.axis l s' m') (inter L n' m'.regular.scales) (fun z => e' _)
    (KSRealign.arrow L.axis s' w r') (inter L t' r'.regular.scales) (fun z => v' _)
    (KSDown.homotopy _ _ _ _ _ _ _ _ _ _ _ _ _ p)

end
end KSPorted