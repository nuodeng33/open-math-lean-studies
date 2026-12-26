module
public import BReflection.TransferResidueConsumer
public import Mathlib.Tactic.Ring

/-! A unit-ideal certificate is an obstruction over every residue field,
and also after any change of the coefficient field. Appending an inverse
variable does not modify the original rows. -/
@[expose] public section
namespace MultiplicationBudget.BReflection.Residue
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {R K : Type*} [CommRing R] [CommRing K]

theorem map_monomial (φ : R →+* K) (x : ℕ → R) : ∀ n i k,
    evalMKey (φ ∘ x) n i k=φ (evalMKey x n i k)
  | 0,_,_ => by simp [evalMKey]
  | n+1,i,k => by
    rw [evalMKey,evalMKey,map_mul,map_pow,map_monomial φ x]
    rfl

theorem map_row (φ : R →+* K) (x : ℕ → R) (n : ℕ) :
    ∀ a, evalSPoly n (φ ∘ x) a=φ (evalSPoly n x a)
  | [] => by simp [evalSPoly]
  | (m,c)::r => by rw [evalSPoly,evalSPoly,map_add,map_mul,map_natCast,
      map_monomial φ x,map_row φ x n]

theorem extend_monomial (x y : ℕ → K) : ∀ n i k, k < 32^n →
    (∀ j<n, y (i+j)=x (i+j)) → evalMKey y (n+1) i k=evalMKey x n i k
  | 0,i,k,hk,_ => by
    rw [pow_zero] at hk
    have h : k=0 := by omega
    simp [evalMKey,h]
  | n+1,i,k,hk,h => by
    have e : y i=x i := h 0 (Nat.succ_pos _)
    have hl : k/32<32^n := by
      rw [Nat.div_lt_iff_lt_mul (by decide : 0<32),←pow_succ]
      exact hk
    have hh (j : ℕ) (hj : j<n) : y (i+1+j)=x (i+1+j) := by
      rw [show i+1+j=i+(j+1) by omega]
      exact h _ (by omega)
    conv_rhs => rw [evalMKey]
    rw [evalMKey,e,extend_monomial x y n _ _ hl hh]

def bounded (n : ℕ) (a : List (ℕ × ℕ)) := a.all fun t => decide (t.1 < 32^n)

theorem extend_rows (x y : ℕ → K) (n : ℕ) (h : ∀ i<n, y i=x i) :
    ∀ a, bounded n a=true → evalSPoly (n+1) y a=evalSPoly n x a
  | [],_ => rfl
  | (m,c)::r,hb => by
    simp only [bounded,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at hb
    have eq (j : ℕ) (hj : j<n) : y (0+j)=x (0+j) := by simpa only [zero_add] using h j hj
    rw [evalSPoly,evalSPoly,extend_monomial x y n 0 m hb.1 eq,extend_rows x y n h r hb.2]

theorem no_root {p n fuel : ℕ} {orig : List ℕ} [Nontrivial K] [Algebra (ZMod p) K]
    (x : ℕ → K) (ha : ∀ u∈orig, evalSPoly n x (unpackSPoly fuel u)=0)
    (hf : (1 : MvPolynomial (Fin n) (ZMod p)) ∈
      Ideal.span {g | ∃ raw∈orig, g=spolyToMvPoly p n (unpackSPoly fuel raw)}) : False :=
  rawIdeal_unit_no_solution (p:=p) (n:=n) (uFuel:=fuel) orig x ha hf

#print axioms map_row
#print axioms extend_rows
#print axioms no_root
end
end MultiplicationBudget.BReflection.Residue
