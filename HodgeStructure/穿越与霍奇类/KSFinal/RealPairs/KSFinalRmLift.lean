import KSFinalRmSwitch

namespace KSFinal
namespace RealPairs

variable {K : Type*} [Field K]

def kernel (x y : Grid) : K := four x (reverseGrid y) * dualForm y (reverseGrid y)

/-- Lift an arbitrary two-slot input by a second inverse pairing,
followed by two four-slot correspondences. -/
def bridge (f : Cell → Cell → K) (u v : Grid) : K :=
  ∑ x, kernel u x * ∑ y, kernel v y * (f x.1 y.1 * form x.2 y.2)

theorem bridge_closed (f : Cell → Cell → K) (u v : Grid) :
    bridge f u v = f (exchange u).1 (exchange v).1 * form (exchange u).2 (exchange v).2 := by
  unfold bridge kernel
  let g : Grid → Grid → K := fun x y => f x.1 y.1 * form x.2 y.2
  have h := recover_sum (fun x => ∑ y, four v (reverseGrid y) * dualForm y (reverseGrid y) *
    g x y) u
  exact h.trans (recover_sum (g (exchange u)) v)

def slot (s : Cell) (a b : Line) : Grid := ((s.1,b),(a,s.2))

/-- The contraction with the two remaining alternating forms. -/
def contract (t : Grid → Grid → K) (s u : Cell) : K :=
  (t (slot s 0 0) (slot u 1 1) - t (slot s 0 1) (slot u 1 0) -
    t (slot s 1 0) (slot u 0 1) + t (slot s 1 1) (slot u 0 0)) / 4

theorem bridge_split [CharZero K] (f : Cell → Cell → K) :
    contract (bridge f) = f := by
  funext s u
  simp only [contract, bridge_closed]
  norm_num [exchange,slot,form,alt]
  ring

theorem bridge_injective [CharZero K] :
    Function.Injective (bridge (K := K)) := by
  intro f g h
  have k := congrArg contract h
  rwa [bridge_split, bridge_split] at k

end RealPairs
end KSFinal
