import KSFullFactorsProducts

namespace KSFactors
open KSUnary KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible incoming outgoing ambient)
open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSPaths (opening closing)
open KSPush (a b c d dual convert)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

def compatible (L : KSSeed.LatticeMap) :=
  (∀ p, launch (ambient L (admissible 4) p) ∧ arrive (dual (ambient L (admissible 4) p))) ∧
  (∀ i j, let k := Reflection.which i j
    pass false (incoming L (admissible k) i) (outgoing L (admissible k) j) ∧
    pass true (dual (outgoing L (admissible k) j)) (dual (incoming L (admissible k) i))) ∧
  (∀ p, arrive (ambient L (admissible 5) p) ∧ launch (dual (ambient L (admissible 5) p)))

theorem products (L : KSSeed.LatticeMap) : compatible L :=
  ⟨fun p => ⟨fun z a => KSFrame.fromDouble z a (ambient L (admissible 4) p),
    fun z a => KSFrame.toDouble z a (dual (ambient L (admissible 4) p))⟩,
   fun i j =>
    let k := Reflection.which i j
    ⟨fun z a => KSFrame.via z false a (incoming L (admissible k) i) (outgoing L (admissible k) j),
     fun z a => KSFrame.via z true a (dual (outgoing L (admissible k) j))
       (dual (incoming L (admissible k) i))⟩,
   fun p => ⟨fun z a => KSFrame.toDouble z a (ambient L (admissible 5) p),
     fun z a => KSFrame.fromDouble z a (dual (ambient L (admissible 5) p))⟩⟩

def equivariant := panels X ∧ endpoints X ∧ compatible L

theorem active : equivariant X := ⟨legs X,ends X,products L⟩

end
end KSFactors