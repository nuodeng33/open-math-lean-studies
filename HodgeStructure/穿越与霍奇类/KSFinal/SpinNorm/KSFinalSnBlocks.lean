import KSFinalSnTwo

namespace KSFinal
namespace SpinNorm

variable {K I : Type*} [Field K]

theorem dot_range {p : Pair K} (h : p ≠ 0) (t : K) :
    ∃ v : Pair K, pairDot v p = t := by
  by_cases z : p.1 = 0
  · have n : p.2 ≠ 0 := fun hz => h (Prod.ext z hz)
    exact ⟨(0,t/p.2),by simp [pairDot,div_mul_cancel₀ _ n]⟩
  exact ⟨(t/p.1,0),by simp [pairDot,div_mul_cancel₀ _ z]⟩

theorem dot_kernel {p : Pair K} (h : p ≠ 0) :
    ∃ v : Pair K, v ≠ 0 ∧ pairDot v p = 0 := by
  refine ⟨perp p, ?_, by simp [perp,pairDot]; ring⟩
  intro q
  exact h (Prod.ext (neg_eq_zero.mp (congrArg Prod.snd q)) (congrArg Prod.fst q))

theorem joint_outputs {a b : I → K} (ha : ∀ i, a i ≠ 0) (hb : ∀ i, b i ≠ 0)
    {x y z u : I → Pair K} (hy : ∀ i, y i ≠ 0) (opp : ∀ i, wedge (x i) (z i) ≠ 0)
    (step : ∀ i, wedge (x i) (y i) = 0 → wedge (y i) (z i) = 0)
    (hu : ∀ i, u i ≠ 0) :
    Function.Surjective (fun v : I → Pair K => fun i =>
      measure (a i) (b i) (x i,y i) (u i) (v i)) ∧
    ∃ v : I → Pair K, ∀ i, v i ≠ 0 ∧ measure (a i) (b i) (x i,y i) (u i) (v i) = 0 := by
  have nz i := read_nonzero (ha i) (hb i) (x := (x i,y i))
    (orbit_separates (hy i) (opp i) (step i)) (hu i)
  constructor
  · intro t
    choose v hv using fun i => dot_range (nz i) (t i)
    refine ⟨v,funext fun i => ?_⟩
    exact (read_value _ _ _ _ _).trans (hv i)
  · choose v hv using fun i => dot_kernel (nz i)
    exact ⟨v,fun i => ⟨(hv i).1, (read_value _ _ _ _ _).trans (hv i).2⟩⟩

end SpinNorm
end KSFinal
