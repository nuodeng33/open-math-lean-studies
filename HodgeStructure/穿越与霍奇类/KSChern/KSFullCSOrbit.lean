import KSFullCSVariance

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

variable {G : Deck N} {A : Forms N}

theorem symbolAt {f : Ops N} (h : symbol N f = 0) (t : T C) (j k : C) :
    (readSquare f j k).val (chosen t) = 0 := by
  let X := (readSquare f j k).val (chosen t)
  have a : first X = 0 := by
    apply componentsSeparate
    intro i
    exact congrFun (congrFun (congrArg Prod.fst (congrFun (congrFun h t) i)) j) k
  have b : second X = 0 := by
    apply componentsSeparate
    intro i
    exact congrFun (congrFun (congrArg Prod.snd (congrFun (congrFun h t) i)) j) k
  change X = 0
  rw [←reconstruct X,a,b,smul_zero,zero_add]

theorem mixedDeck (a : Descends G A) (J : M ℝ) (i j : C) (x : V) (n : C → ℤ) :
    (mixed a.smoothness J i j).val (x+lattice n) * G.change n x =
      G.change n x * (mixed a.smoothness J i j).val x := by
  have r (y : V) : (mixed a.smoothness J i j).val y =
      field A (e i) (e j) y - field A (Je J i) (Je J j) y +
       Complex.I • (field A (Je J i) (e j) y + field A (e i) (Je J j) y) := rfl
  simp only [r,add_mul,mul_add,sub_mul,mul_sub,smul_mul_assoc,
      mul_smul_comm,a.covariance]

theorem barZero (a : Descends G A) (J : M ℝ)
    (h : symbol N (bar a.smoothness J * bar a.smoothness J) = 0) :
    bar a.smoothness J * bar a.smoothness J = 0 := by
  apply detectsBar
  intro i j
  apply Subtype.ext
  funext x
  have e : proj (chosen (proj x)-x) = 0 := by rw [map_sub,projects,sub_self]
  obtain ⟨n,d⟩ := (kernelProj _).mp e
  have p := mixedDeck a J i j x n
  have r := symbolAt h (proj x) i j
  rw [readBar] at r
  rw [d,add_sub_cancel,r,zero_mul] at p
  rw [readBar]
  exact ((G.invertible n x).mul_right_eq_zero).mp p.symm

theorem vanishing (a : Descends G A) (J : M ℝ) (h : J*J = -1) :
    bar a.smoothness J * bar a.smoothness J = 0 ↔
      ∀ t i, KSEnergy.turn J (colours A t i) = colours A t i := by
  constructor
  · intro z t i
    apply (antiPartZero h _).mp
    rw [←actualSymbol a,z,map_zero]
    rfl
  intro e
  apply barZero a
  funext t i
  rw [actualSymbol a,(antiPartZero h _).mpr (e t i)]
  rfl

end
end KSChern
