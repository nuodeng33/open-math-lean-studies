import KSFullAssemblyCross

namespace KSAssembly
open KSBlock KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ slots)
open KSPlane (reset Lift admissible ambient incoming outgoing)
open KSPaths (pathA pathB pathC oppositeA oppositeB oppositeC)
open KSPush (a b c d dual convert)
open KSLocal (Reflection)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L) (z : V)

def entry (s : Fin 6) (t p i : Bool) (m : Γ) := b X m (reset m z) s t p i
def exit (s : Fin 6) (t p i : Bool) (m : Γ) := c X m (reset m z) s t p i
def initial (i : Bool) (m : Γ) := a X m (reset m z) i
def final (i : Bool) (m : Γ) := d X m (reset m z) i

theorem fixedIn (s : Fin 6) (t p i : Bool) : depends t (entry X z s t p i) :=
  single z t (KSSingle.entering L 4 p i) s 4 i (X.enter p i)

theorem fixedOut (s : Fin 6) (t p i : Bool) : depends t (exit X z s t p i) :=
  single z t (KSSingle.leaving L 5 p i) s 5 i (X.leave p i)

def forward :=
  (∀ p i, first z (!i) (ambient L (admissible 4) p) (pathA X p i)
    (initial X z i) (entry X z 4 (!(!i)) p i)) ∧
  (∀ i j p, let k := Reflection.which i j
    middle z false (KSPlane.between L (admissible k) i j) (pathB X i j p)
      (entry X z k false p i) (exit X z k true p j)) ∧
  (∀ p i, last z i (KSPlane.pairing L (admissible 5) p) (pathC X p i)
    (exit X z 5 i p i) (final X z i))

theorem direct : forward X z :=
  ⟨fun p i => primary _ _ _ _ _ _
    (fun m => (KSJoin.directAll X m (reset m z)).1 p i) (fixedIn X z 4 (!(!i)) p i),
   fun i j p => via _ _ _ _ _ _
    (fun m => (KSJoin.directAll X m (reset m z)).2.1 i j p) (fixedIn X z _ false p i)
      (fixedOut X z _ true p j),
   fun p i => terminal _ _ _ _ _ _
    (fun m => (KSJoin.directAll X m (reset m z)).2.2 p i) (fixedOut X z 5 i p i)⟩

end
end KSAssembly