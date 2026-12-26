module

public import TensorFrontiers.TR10.Cubic.Normalize.Sparse

/-!
# Sparse dual cochain reduction

Choose a root and direct each selected tree edge toward its parent.
The depth equations make the potential telescope. All other edges are
discharged by wheel equations, possibly in integer combinations.
-/

@[expose] public section
set_option autoImplicit false

namespace TensorFrontiers.TR10.Cubic.Normalize.Sparse

variable {κ δ γ : Type}

structure Graph (κ δ γ : Type) where
  ends : δ → κ × κ
  wheel : γ → List (Bool × δ)

/-- false follows the stored orientation. -/
def dir (G : Graph κ δ γ) (x : Bool × δ) : κ × κ :=
  if x.1 then (G.ends x.2).swap else G.ends x.2

def signed (x : Bool × δ) : ℤ × δ :=
  (if x.1 then -1 else 1, x.2)

def row (G : Graph κ δ γ) (r : γ) : Row δ := (G.wheel r).map signed

inductive Reason (γ : Type) where
  | tree
  | wheel (r : γ)
  | combination (terms : Row γ)
  deriving Repr

structure Plan (κ δ γ : Type) where
  parent : κ → κ
  depth : κ → ℕ
  level : δ → ℕ
  why : δ → Reason γ

variable (G : Graph κ δ γ) (C : Plan κ δ γ)

def parentOk [DecidableEq κ] (x y : κ) : Bool :=
  decide (C.parent x = y) && decide (C.depth x = C.depth y + 1)

/-- No recursive verification of tree paths is required. Depth compatibility
is checked only on the edges which use the tree rule. -/
def stepOk [DecidableEq κ] [DecidableEq δ] (e : δ) : Bool :=
  match C.why e with
  | .tree => parentOk C (G.ends e).1 (G.ends e).2 ||
    parentOk C (G.ends e).2 (G.ends e).1
  | .wheel r => pivot C.level e (row G r)
  | .combination L => pivot C.level e (combine (row G) L)

def check [DecidableEq κ] [DecidableEq δ] [Fintype δ] : Bool :=
  decide (∀ e, stepOk G C e = true)

noncomputable section

def pathSum (b : κ → κ → ℂ) : ℕ → κ → ℂ
  | 0, _ => 0
  | n+1, x => b x (C.parent x) + pathSum b n (C.parent x)

def potential (b : κ → κ → ℂ) (x : κ) : ℂ := pathSum C b (C.depth x) x

def residual (b : κ → κ → ℂ) (e : δ) : ℂ :=
  b (G.ends e).1 (G.ends e).2 -
    (potential C b (G.ends e).1 - potential C b (G.ends e).2)

theorem potential_edge [DecidableEq κ] (b : κ → κ → ℂ) (x y : κ)
    (h : parentOk C x y = true) :
    b x y = potential C b x - potential C b y := by
  simp only [parentOk, Bool.and_eq_true, decide_eq_true_eq] at h
  unfold potential
  rw [h.2, pathSum, h.1, add_sub_cancel_right]

theorem tree_sound [DecidableEq κ] (b : κ → κ → ℂ) (e : δ)
    (h : (parentOk C (G.ends e).1 (G.ends e).2 ||
      parentOk C (G.ends e).2 (G.ends e).1) = true)
    (ha : b (G.ends e).1 (G.ends e).2 + b (G.ends e).2 (G.ends e).1 = 0) :
    residual G C b e = 0 := by
  unfold residual
  rw [Bool.or_eq_true] at h
  rcases h with hf|hr
  · rw [potential_edge C b _ _ hf, sub_self]
  rw [potential_edge C b _ _ hr] at ha
  rw [sub_eq_zero]
  exact (eq_neg_of_add_eq_zero_left ha).trans (neg_sub _ _)

variable [DecidableEq κ] [DecidableEq δ] [Fintype δ]

theorem all_zero {b : κ → κ → ℂ} (hc : check G C = true)
    (ha : ∀ e, b (G.ends e).1 (G.ends e).2 + b (G.ends e).2 (G.ends e).1 = 0)
    (hw : ∀ r, eval (residual G C b) (row G r) = 0) :
    ∀ e, residual G C b e = 0 := by
  have hs : ∀ e, stepOk G C e = true := of_decide_eq_true hc
  have aux (d : ℕ) : ∀ e, C.level e < d → residual G C b e = 0 := by
    induction d with
    | zero => intro e he; omega
    | succ d ih =>
      intro e he
      have hstep := hs e
      have hp : ∀ j, C.level j < C.level e → residual G C b j = 0 :=
        fun j hj => ih j (by omega)
      unfold stepOk at hstep
      cases hwit : C.why e with
      | tree =>
        rw [hwit] at hstep
        exact tree_sound G C b e hstep (ha e)
      | wheel r =>
        rw [hwit] at hstep
        exact pivot_sound hstep (hw r) hp
      | combination L =>
        rw [hwit] at hstep
        exact pivot_sound hstep (eval_combination hw L) hp
  exact fun e => aux _ e (Nat.lt_succ_self _)

end
end TensorFrontiers.TR10.Cubic.Normalize.Sparse
