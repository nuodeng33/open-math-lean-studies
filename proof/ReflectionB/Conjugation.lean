module

public import ReflectionB.Geometric

/-! The geometric generic degree counts distinct ordered solutions. Conjugation fixes exactly the real ordered solutions. -/
@[expose] public section
namespace MultiplicationBudget.ReflectionB
open OrderedB MvPolynomial
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

variable {E : Type} [Field E] [CharZero E] {v : Slots E}

theorem geometric (hv : AlgebraicIndependent ℚ v) [IsAlgClosed E] :
    Finite (Fiber v) ∧ Nat.card (Fiber v) = N := by
  let _ : Algebra Kfield E := (base hv).toRingHom.toAlgebra
  let _ := degree_finite
  obtain ⟨e⟩ := model hv
  exact ⟨Finite.of_equiv (Lfield →ₐ[Kfield] E) e,
    (Nat.card_congr e.symm).trans (Nat.card_eq_fintype_card.trans (AlgHom.card ..))⟩

theorem finite_real {x : Slots ℝ} (hx : AlgebraicIndependent ℚ x) :
    Finite (Fiber x) := by
  let _ : Algebra Kfield ℝ := (base hx).toRingHom.toAlgebra
  let _ := degree_finite
  obtain ⟨e⟩ := model hx
  exact Finite.of_equiv (Lfield →ₐ[Kfield] ℝ) e

variable (x : Slots ℝ)

abbrev up : Slots ℂ := Complex.ofRealHom ∘ x

def conjFiber (u : Fiber (up x)) : Fiber (up x) :=
  ⟨starRingEnd ℂ ∘ u.val, by
    rw [← map_vec,u.property]
    ext i : 1
    exact Complex.conj_ofReal (x i)⟩

theorem conjugate_twice : Function.Involutive (conjFiber x) :=
  fun u => Subtype.ext (funext fun i => star_star (u.val i))

def descend (u : Fiber x) : Function.fixedPoints (conjFiber x) :=
  ⟨⟨up u.val,by rw [up,← map_vec,u.property]⟩,
    Subtype.ext (funext fun i => Complex.conj_ofReal (u.val i))⟩

theorem descent_bijective : Function.Bijective (descend x) := by
  constructor
  · intro u v h
    apply Subtype.ext
    exact funext fun i => Complex.ofReal_injective (congrFun (congrArg
      (fun a : Function.fixedPoints (conjFiber x) => a.val.val) h) i)
  rintro ⟨⟨v,hv⟩,h⟩
  have he : ∀ i, ∃ a : ℝ, v i = (a:ℂ) := by
    intro i
    apply Complex.conj_eq_iff_real.mp
    exact congrFun (congrArg (fun a : Fiber (up x) => a.val) h) i
  choose w hw using he
  have h' : v = up w := funext hw
  have hw' : vec (raw w) = x := by
    rw [h',up,← map_vec] at hv
    exact funext fun i => Complex.ofReal_injective (congrFun hv i)
  exact ⟨⟨w,hw'⟩,Subtype.ext (Subtype.ext h'.symm)⟩

end
end MultiplicationBudget.ReflectionB
