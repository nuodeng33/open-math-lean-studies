import KSFullUniformInverse

namespace KSUniform
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V I goodAt)
variable {J : Type}

open KSSeed (Period displacement)
open KSDeck (Γ)
open KSUnary (first second)
variable (p : V) (b : Bool) (v : J → Period)

def pair : R J × R J :=
  (X p (first b) (fun j => (v j).1),X p (second b) (fun j => (v j).2))

def onSheet : Set J := {j | KSSingle.coords b p = displacement (v j)}

theorem onSheetEq :
    onSheet p b v = fixed p (first b) (fun j => (v j).1) ∩
      fixed p (second b) (fun j => (v j).2) := by
  ext j
  exact Prod.ext_iff

theorem normal {j : J} (h : j ∈ onSheet p b v) :
    (proj j (pair p b v).1,proj j (pair p b v).2) =
    (KSGerm.X (first b),KSGerm.X (second b)) := by
  rw [onSheetEq] at h
  exact Prod.ext (centered _ _ _ h.1) (centered _ _ _ h.2)

theorem oneInverse :
    ∃ a b' : R J, (pair p b v).1*a+(pair p b v).2*b'=1-e (onSheet p b v) := by
  let i := first b
  let k := second b
  let u := fun j => (v j).1
  let w := fun j => (v j).2
  refine ⟨inv p i u, inv p k w * e (fixed p i u),?_⟩
  rw [onSheetEq,←prod]
  change X p i u * inv p i u + X p k w * (inv p k w * e (fixed p i u)) = _
  rw [←mul_assoc,disjoint,disjoint]
  ring

def both : Set Γ :=
  onSheet p false Prod.fst ∩ onSheet p true Prod.snd

def f := pair (J:=Γ) p false Prod.fst
def g := pair (J:=Γ) p true Prod.snd

theorem twoInverse :
    ∃ a b' c d : R Γ, (f p).1*a+(f p).2*b' + ((g p).1*c+(g p).2*d) = 1-e (both p) := by
  obtain ⟨a,b',h⟩ := oneInverse (J:=Γ) p false Prod.fst
  obtain ⟨c,d,k⟩ := oneInverse (J:=Γ) p true Prod.snd
  let x := e (J:=Γ) (onSheet p false Prod.fst)
  refine ⟨a,b',c*x,d*x,?_⟩
  rw [f,g,h,←mul_assoc,←mul_assoc,←add_mul,k,both,←prod]
  unfold x
  ring

end
end KSUniform