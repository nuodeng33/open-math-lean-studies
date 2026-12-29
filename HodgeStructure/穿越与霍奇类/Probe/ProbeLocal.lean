import ProbeBridge
import Mathlib.Tactic.FinCases
import Mathlib.LinearAlgebra.Matrix.Notation

noncomputable section
namespace ThreeTests
open Matrix Set
open scoped Matrix.Norms.Elementwise
open scoped ComplexOrder
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
open StructureCompetition

def opens (A : Sq ι) := {X : Sq ι | ¬ blind A X}

omit [DecidableEq ι] in
theorem opensOpen (A : Sq ι) : IsOpen (opens A) := by
  exact exposedOpen.preimage (f := fun X => A*X) (by fun_prop)

theorem sectionOver {A : Sq ι} (hA : A.PosDef) (z : Space ι) :
    ∃ q : Sq ι → Space ι, ContinuousOn q (opens A) ∧ ∀ X ∈ opens A, output (q X) = X := by
  classical
  let q := fun X : Sq ι => if h : X ∈ opens A then
       ((⟨A⁻¹,hA.inv⟩,⟨A*X,h⟩) : Space ι) else z
  refine ⟨q,?_,?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have he : (opens A).domRestrict q =
       fun x : opens A => ((⟨A⁻¹,hA.inv⟩,⟨A*x.val,x.property⟩) : Space ι) := by
      funext x
      simp [Set.domRestrict,q,x.property]
    rw [he]
    fun_prop
  · intro X hx
    have ha := (Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit
    simp [output,q,hx,←mul_assoc,nonsing_inv_mul A ha]

theorem threeLocal {a b c : ι} (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b)
    (w : ι → ℕ) (hw : Function.Injective w)
    {K : Set (Sq ι)} (h0 : 0 ∉ K) : ExactLocal output K 3 := by
  let A : Fin 3 → Sq ι := ![1,second w,third a b]
  have hp (i : Fin 3) : (A i).PosDef := by
    fin_cases i
    · exact Matrix.PosDef.one
    · exact secondPositive w
    · exact thirdPositive a b
  have : ConnectedSpace (Space ι) := spaceConnected hab
  let z := Classical.arbitrary (Space ι)
  choose q hq hq' using fun i => sectionOver (hp i) z
  refine ⟨fun i => opens (A i),q,?_,fun i => ⟨opensOpen _,hq i,hq' i⟩⟩
  intro X hx
  by_contra hn
  have hn' (i : Fin 3) : blind (A i) X :=
    Classical.byContradiction fun he => hn (mem_iUnion.mpr ⟨i,he⟩)
  have h := triple hab hca hcb w hw X (hn' 0) (hn' 1) (hn' 2)
  exact h0 (h ▸ hx)

end ThreeTests
