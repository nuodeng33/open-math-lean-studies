module

public import QELowest

@[expose] public section
noncomputable section
open Set MeasureTheory SignType
open scoped Classical RealInnerProductSpace
open MAIS.PolynomialBranches MAIS.RealQuantifierElimination
open MvPolynomial
namespace Dictionary.QE
variable {A I J : Type} {m n : ℕ}

def residual2P (u v w : Vec I n) (a b : P I) : Vec I n :=
  fun k => u k - (a*v k + b*w k)

@[simp] lemma residual2_eval (x : I → ℝ) (u v w : Vec I n) (a b : P I) :
    vec x (residual2P u v w a b) = vec x u - (aeval x a • vec x v + aeval x b • vec x w) := by
  ext k; simp [residual2P]

def nearP (u v w : Vec I n) (ε δ : P I) : Formula I :=
  let r : Vec (Bool ⊕ I) n := residual2P (fun k => up (u k)) (fun k => up (v k))
    (fun k => up (w k)) (bound false) (bound true)
  existsVec (A := Bool) (.and (leP (up δ) (bound false))
    (.and (leP (up δ) (bound true)) (.and (leP 0 (up ε)) (leP (dotP r r) ((up ε)^2)))))

@[simp] lemma near_iff (x : I → ℝ) (u v w : Vec I n) (ε δ : P I) :
    (nearP u v w ε δ).Holds x ↔
    ∃ a b : ℝ, aeval x δ ≤ a ∧ aeval x δ ≤ b ∧ 0 ≤ aeval x ε ∧
      ⟪vec x u - (a • vec x v + b • vec x w),
       vec x u - (a • vec x v + b • vec x w)⟫ ≤ (aeval x ε)^2 := by
  simp only [nearP,existsVec_iff,Formula.Holds,leP_iff,dotP_eval,residual2_eval,vec_up,up_eval,
    bound_eval,map_zero,map_pow]
  exact ⟨fun ⟨f,h⟩ => ⟨f false,f true,h⟩,fun ⟨a,b,h⟩ => ⟨fun q => if q then b else a,h⟩⟩

def liveP (lam : P I) (y : Vec I n) (B : MatrixP I n m) (j : Fin m) : Formula I :=
  existsVec (A := Fin m)
    (.and (statP (up lam) (fun k => up (y k)) (raised B) bound) (ltP 0 (bound j)))

@[simp] lemma live_iff (x : I → ℝ) (lam : P I) (y : Vec I n) (B : MatrixP I n m)
    (j : Fin m) :
    (liveP lam y B j).Holds x ↔
      ∃ z : Code m, Algebraic.Stationary (aeval x lam) (vec x y) (mat x B) z ∧ 0 < z j := by
  have h (v : Fin m → ℝ) : code (Sum.elim v x) bound = v := by funext i; simp [code]
  simp only [liveP,existsVec_iff,Formula.Holds,stat_iff,up_eval,vec_up,raised_eval,h,
    ltP_iff,bound_eval,map_zero]

variable [Fintype A]

def mixP (lam : P I) (y : A → Vec I n) (p : A → P I) (V B : MatrixP I n m)
    (ε δ : P I) : Formula I :=
  .anyFinite fun j =>
    .and (.anyFinite fun k => .and (ltP 0 (p k)) (liveP lam (y k) B j))
      (.anyFinite fun i => .anyFinite fun l => .and (.constant (decide (i < l)))
        (.and (nearP (B j) (V i) (V l) ε δ)
          (.and (leP (dotP (B j) (V i)) (1-δ)) (leP (dotP (B j) (V l)) (1-δ)))))

@[simp] lemma mix_iff (x : I → ℝ) (lam : P I) (y : A → Vec I n) (p : A → P I)
    (V B : MatrixP I n m) (ε δ : P I) :
    (mixP lam y p V B ε δ).Holds x ↔ Algebraic.Mix (aeval x lam)
      (fun i => vec x (y i)) (fun i => aeval x (p i)) (mat x V) (mat x B) (aeval x ε) (aeval x δ) := by
  simp only [mixP,Formula.holds_anyFinite,Formula.Holds,ltP_iff,live_iff,map_zero,
    decide_eq_true_eq,near_iff,leP_iff,dotP_eval,map_sub,map_one]
  rfl

#print axioms mix_iff
end Dictionary.QE
