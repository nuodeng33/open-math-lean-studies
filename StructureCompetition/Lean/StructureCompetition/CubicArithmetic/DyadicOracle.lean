module

public import StructureCompetition.CubicArithmetic.RadicalSign
public import StructureCompetition.CubicArithmetic.Correctness

/-! Substitute the manuscript sign test for recursive squaring throughout the menu algorithm. -/
@[expose] public section
namespace StructureCompetition.CubicArithmetic

open Filter Topology StructureCompetition.CubicMenus

def expand : List Term → List DyadicTest.Term
  | [] => []
  | a::l => (a.constant,1) :: (a.coeff,a.rad) :: expand l

lemma read_expand (l : List Term) : DyadicTest.readQ (expand l) = (l.map readTerm).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [expand,readTerm,DyadicTest.readQ,add_assoc] at ih ⊢
    rw [ih]

def dyadicTest (l : List Term) : Bool :=
  decide (DyadicTest.radicalSign (expand l) ≠ .lt)

theorem same_test : dyadicTest = testSum := by
  funext l
  apply Bool.eq_iff_iff.mpr
  rw [dyadicTest,decide_eq_true_eq,ne_eq,DyadicTest.sign_neg,read_expand,
    not_lt,testSum_correct]

def dyadicMass (F : ℕ → ℕ → Term) : MassOracle where
  step p i := dyadicTest [F p (i+1),opposite (F p i)]
  bindStep p q g i :=
    dyadicTest [F p (i+1),F q (g-(i+1)),opposite (F p i),opposite (F q (g-i))]
  single p i := dyadicTest [F p i,⟨-1,0,0⟩]
  pair p q i j := dyadicTest [F p i,F q j,⟨-1,0,0⟩]

theorem same_mass : dyadicMass = exactOracle := by
  funext F
  simp only [dyadicMass,same_test,exactOracle]

def dyadicOracle (e : Exponent) (b w : ℚ) : MassOracle :=
  match e with
  | .one => dyadicMass (massOne b w)
  | .two => dyadicMass (massTwo b w)

theorem same_oracle : dyadicOracle = oracle := by
  funext e b w
  cases e <;> simp only [dyadicOracle,oracle,same_mass]

def dyadicSolve (n : ℕ) (e : Exponent) (b w : ℚ) (j : ℕ) : Option (List ℕ) :=
  if w = 0 then
    let N := rationalCap n e b
    if cutCount n N ≤ j then some (exactCuts n N) else none
  else positiveMenu (dyadicOracle e b w) n j

theorem same_solve : dyadicSolve = solve := by
  funext n e b w j
  simp only [dyadicSolve,solve,same_oracle]

open scoped Matrix.Norms.L2Operator

theorem dyadic_game {n j : ℕ} {b w : ℚ} {a : ℝ} {𝕜 : Type*} [RCLike 𝕜]
    (e : Exponent) (ha : 0 < a) (hb : (b:ℝ) = 2*a^3) (hw : 0 ≤ w)
    (hn : 0 < n) (hj : 1 ≤ j)
    {K : Set (Schatten 𝕜 n (degree_pos e))} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    let f := cubic (degree_pos e) a
    ((dyadicSolve n e b w j).isSome = true ↔ W_R f K j ≤ w) ∧
      ∀ L, dyadicSolve n e b w j = some L →
        ∃ (T : Finset (Fin (n+1))) (hT : T.Nonempty), L.toFinset = T.image Fin.val ∧
          L.Pairwise (· < ·) ∧ L.length = T.card ∧ L.length ≤ j ∧
          menuErr (normCut (degree_pos e) b) K T hT ≤ w ∧
          ∀ k, 1 ≤ k → (W_R f K k ≤ w ↔ L.length ≤ k) := by
  rw [same_solve]
  exact solve_game e ha hb hw hn hj hK hSK hKB

end StructureCompetition.CubicArithmetic
