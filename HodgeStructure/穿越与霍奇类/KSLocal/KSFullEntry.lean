import KSFullRestriction

namespace KSLocal.Reflection
open KSKoszul

variable {T I R S : Type*} [AddCommGroup T] [Fintype I] [DecidableEq I]
  [CommRing R] [CommRing S] {f g : R × R}

variable (L : Reflection T I S) (v : KSLocal.Chart T)

def start (i : Bool) : S →ₗ[S] PairBox I S :=
  if i then LinearMap.toSpanSingleton S _ (L.θ v.w) else coeval

def source (p i : Bool) : FourBox I S := L.enter v p i (L.start v i 1)

def target (p j : Bool) : FourBox I S →ₗ[S] S := evaluation.comp (L.leave v p j)

theorem sourceFormula (p : Bool) :
    L.source v p false = outer 1 (L.θ (if p then v.a else v.w)) := by
  cases p <;> simp [source,start,coeval,enter,onLeft,onRight]

theorem sourceEq (p : Bool) (h : v.meets 4) :
    L.source v p false = L.source v p true := by
  have a : L.start v false 1 = 1 := by simp [start,coeval]
  have b : L.start v true 1 = L.θ v.w := by simp [start]
  rw [source,source,a,b]
  cases p
  · exact (L.atSource v h).1
  · exact (L.atSource v h).2

theorem targetFormula (p : Bool) (F : FourBox I S) :
    L.target v p false F = last (cap₂ F) := by cases p <;> rfl

theorem targetEq (p : Bool) (h : v.meets 5) :
    L.target v p false = L.target v p true := by
  apply LinearMap.ext
  intro P
  cases p
  · exact finalPair P
  · exact L.atTarget v h P

theorem sourceChains (p : Bool) (h : v.meets 4) (x : Both S) :
    L.enter v p false (act (L.start v false) (forgetG x) 0) =
      L.enter v p true (act (L.start v true) (forgetF x) 0) := by
  have e : L.enter v p false (L.start v false 1) =
      L.enter v p true (L.start v true 1) := L.sourceEq v p h
  have k (u : S →ₗ[S] PairBox I S) (r : S) : u r = r • u 1 := by rw [←map_smul,smul_eq_mul,mul_one]
  simp only [act,forgetBoth,k (L.start v false) (forgetF x 0),k (L.start v true) (forgetF x 0),
    map_smul,e]

theorem targetChains (p : Bool) (h : v.meets 5) (P : FourBox I S) :
    addG (act evaluation (bottom (L.leave v p false P))) =
      addF (act evaluation (bottom (L.leave v p true P))) := by
  rw [actBottom,actBottom,addBoth]
  exact congrArg (fun t => addF (bottom t)) (LinearMap.congr_fun (L.targetEq v p h) P)

theorem unitVia [Nontrivial S] (i j : Bool) (h : v.meets (which i j)) (k : I) :
    L.via v false i j 1 ≠ 0 := by
  have Θ : L.θ v.w ≠ 0 := by
    intro e
    have z := L.coherence v.w
    rw [e,zero_mul] at z
    simpa using congrArg (fun B : PairBox I S => B k k) z
  have u : (1:PairBox I S) ≠ 0 := by
    intro z
    simpa using congrArg (fun B : PairBox I S => B k k) z
  cases i <;> cases j
  · change cap₂ (L.first₁ v 1) ≠ 0
    rw [(L.cross₁₂ v h _).2,one_mul]
    exact Θ
  · change cap₃ (L.first₁ v 1) ≠ 0
    rw [(L.cross₁₃ v h _).2,mul_one]
    exact Θ
  · change cap₂ (first₄ (1:PairBox I S)) ≠ 0
    rw [(L.cross₄₂ v h _).2]
    exact u
  · change cap₃ (first₄ (1:PairBox I S)) ≠ 0
    rw [(L.cross₄₃ v h _).2]
    exact u

theorem unitSource [Nontrivial S] (p : Bool) (k : I) : L.source v p false ≠ 0 := by
  rw [L.sourceFormula]
  intro h
  have e : L.θ (if p then v.a else v.w) = 0 := by
    ext i j
    simpa [outer] using congrFun (congrFun (congrFun (congrFun h k) i) k) j
  have u := L.coherence (if p then v.a else v.w)
  rw [e,zero_mul] at u
  simpa using congrArg (fun B : PairBox I S => B k k) u

end KSLocal.Reflection
