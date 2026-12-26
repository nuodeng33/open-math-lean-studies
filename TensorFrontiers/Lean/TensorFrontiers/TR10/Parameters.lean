module

public import TensorFrontiers.TR10.Terms
public import TensorFrontiers.TR10.Menu

/-! Compile the two degeneration tests with independent parameter blocks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open TensorFrontiers.Exact Set
open scoped Classical

namespace TensorFrontiers.TR10


namespace Projection

variable (d n r : ℕ)

abbrev Param := (Fin r × Fin d × Fin n) ⊕ (Fin r × Option (Fin n))
abbrev Slot := Option (Option ((Word d n ⊕ Param d n r) × Bool))

def level : Slot d n r := none
def eps : Slot d n r := some none
def target (v : Word d n × Bool) : Slot d n r := some (some (.inl v.1,v.2))
def item (v : Param d n r × Bool) : Slot d n r := some (some (.inr v.1,v.2))

def input (a : Word d n) : PairExpr (Slot d n r) :=
  (MvPolynomial.X (target d n r (a,false)), MvPolynomial.X (target d n r (a,true)))

def parameter (a : Param d n r) : PairExpr (Slot d n r) :=
  (MvPolynomial.X (item d n r (a,false)), MvPolynomial.X (item d n r (a,true)))

def general (a : Word d n) : PairExpr (Slot d n r) :=
  PairExpr.sum fun j => PairExpr.prod fun i => parameter d n r (.inl (j,i,a i))

def power (a : Word d n) : PairExpr (Slot d n r) :=
  PairExpr.sum fun j => PairExpr.mul (parameter d n r (.inr (j,none)))
    (PairExpr.prod fun i => parameter d n r (.inr (j,some (a i))))

variable {d n r}
def tRead (u : Slot d n r → ℝ) : Tensor d n :=
  PairExpr.read u ∘ input d n r

def cRead (u : Slot d n r → ℝ) : Factors d n r :=
  fun j i l => PairExpr.read u (parameter d n r (.inl (j,i,l)))

def pRead (u : Slot d n r → ℝ) : Powers n r :=
  (fun j => PairExpr.read u (parameter d n r (.inr (j,none))),
   fun j l => PairExpr.read u (parameter d n r (.inr (j,some l))))

def replace (u : Slot d n r → ℝ) (A : Factors d n r) (B : Powers n r) :
    Slot d n r → ℝ
  | some (some (.inr (.inl (j,i,l)), b)) => if b then (A j i l).im else (A j i l).re
  | some (some (.inr (.inr (j,none)), b)) => if b then (B.1 j).im else (B.1 j).re
  | some (some (.inr (.inr (j,some l)), b)) => if b then (B.2 j l).im else (B.2 j l).re
  | k => u k

theorem replace_fixed (u : Slot d n r → ℝ) A B :
    Test.Fixed (labels (item d n r)) u (replace u A B) := by
  rintro (_|(_|⟨a|a,b⟩)) hi
  · rfl
  · rfl
  · rfl
  exact (hi ((mem_labels _ _).mpr ⟨(a,b),rfl⟩)).elim

@[simp] theorem replace_c (u : Slot d n r → ℝ) (A : Factors d n r) (B : Powers n r) :
    cRead (replace u A B) = A := by
  ext j i l
  simp [cRead, PairExpr.read, parameter, item, replace]

@[simp] theorem replace_p (u : Slot d n r → ℝ) (A : Factors d n r) (B : Powers n r) :
    pRead (replace u A B) = B := by
  ext <;> simp [pRead, PairExpr.read, parameter, item, replace]

theorem fixed_t {u v : Slot d n r → ℝ} (h : Test.Fixed (labels (item d n r)) u v) :
    tRead v = tRead u := by
  have hv (a) : v (target d n r a) = u (target d n r a) :=
    h _ (by simp [target,item])
  funext a
  simp [tRead,input,PairExpr.read,hv]

theorem general_eval (u : Slot d n r → ℝ) :
    PairExpr.read u ∘ general d n r = cp (cRead u) := by
  funext a
  simp [general,cp,cRead]

theorem power_eval (u : Slot d n r → ℝ) :
    PairExpr.read u ∘ power d n r = powers d (pRead u) := by
  funext a
  simp [power,powers,pRead]

end Projection

end TensorFrontiers.TR10
