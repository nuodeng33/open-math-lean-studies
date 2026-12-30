module

public import LogRank.BrookWordSingle

/-! A shuffle in each register, truncated independently at half the total degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Moment Jet
open scoped Classical

variable {I : Type} [Fintype I]

def ShuffleTable.pairMat (T : ShuffleTable I) :
    Matrix (I × I) ((I × I) × (I × I)) ℝ :=
  Matrix.of fun w p => T.mat w.1 (p.1.1,p.2.1) * T.mat w.2 (p.1.2,p.2.2)

private theorem separate (a b c d : I → ℝ) :
    (∑ i : I × I, a i.1 * b i.2 * (c i.1 * d i.2)) =
    (∑ i, a i * c i) * ∑ i, b i * d i := by
  rw [Fintype.sum_prod_type,Finset.sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

def ShuffleTable.pair (T : ShuffleTable I) : ShuffleTable (I × I) where
  mat := T.pairMat
  nil := (T.nil,T.nil)
  deg i := T.deg i.1 + T.deg i.2
  deg_zero i := by rw [Nat.add_eq_zero_iff,T.deg_zero,T.deg_zero,Prod.ext_iff]
  degree i j w h := by
    simp only [pairMat,of_apply]
    by_cases h₁ : T.deg i.1 + T.deg j.1 = T.deg w.1
    · rw [T.degree i.2 j.2 w.2 (by omega),mul_zero]
    rw [T.degree i.1 j.1 w.1 h₁,zero_mul]
  unit i w := by
    simp only [pairMat,of_apply,T.unit]
    split_ifs <;> simp_all [Prod.ext_iff]
  comm i j w := by
    simp only [pairMat,of_apply]
    rw [T.comm i.1 j.1,T.comm i.2 j.2]
  assoc x y z w := by
    simp only [pairMat,of_apply]
    rw [separate (fun i => T.mat w.1 (i,z.1)) (fun i => T.mat w.2 (i,z.2))
      (fun i => T.mat i (x.1,y.1)) (fun i => T.mat i (x.2,y.2)),
      separate (fun i => T.mat w.1 (x.1,i)) (fun i => T.mat w.2 (x.2,i))
      (fun i => T.mat i (y.1,z.1)) (fun i => T.mat i (y.2,z.2)),T.assoc,T.assoc]

abbrev table₂ (Z : Type) [Fintype Z] (k : ℕ) := (table₁ Z k).pair

abbrev R₂ (Z : Type) [Fintype Z] (k : ℕ) := ShuffleRing (table₂ Z k)

def coeff₂ (Z : Type) [Fintype Z] (k : ℕ) : R₂ Z k ≃ₗ[ℝ] (Duo Z k → ℝ) :=
  ShuffleRing.coeff (table₂ Z k)

def constant₂ (Z : Type) [Fintype Z] (k : ℕ) : R₂ Z k →ₐ[ℝ] ℝ :=
  ShuffleRing.constant (table₂ Z k)

def positive₂ (Z : Type) [Fintype Z] (k : ℕ) : Ideal (R₂ Z k) :=
  RingHom.ker (constant₂ Z k).toRingHom

variable {Z : Type} [Fintype Z] {k : ℕ}

theorem coeff₂_mul (a b : R₂ Z k) (u v : Key Z k) :
    coeff₂ Z k (a*b) (u,v) =
      ∑ p : Duo Z k, cut Z k p u * ∑ q : Duo Z k, cut Z k q v *
        (coeff₂ Z k a (p.1,q.1) * coeff₂ Z k b (p.2,q.2)) := by
  change (((table₁ Z k).pairMat) *ᵥ tens a.entries b.entries) (u,v) = _
  simp only [ShuffleTable.pairMat,mulVec,dotProduct,of_apply,tens,Fintype.sum_prod_type,
    Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun l _ =>
    sum_congr rfl fun m _ => mul_assoc _ _ _

@[simp] theorem coeff₂_one (Z : Type) [Fintype Z] (k : ℕ) :
    coeff₂ Z k 1 = tens (Jet.one Z k) (Jet.one Z k) := by
  funext p
  change (1 : R₂ Z k).entries p = _
  rw [ShuffleRing.entries_one]
  dsimp only [table₂,ShuffleTable.pair,table₁,tens,Jet.one]
  by_cases h₁ : p.1 = empty Z k <;> by_cases h₂ : p.2 = empty Z k <;>
    simp [Prod.ext_iff,h₁,h₂]

@[simp] theorem constant₂_apply (a : R₂ Z k) :
    constant₂ Z k a = coeff₂ Z k a (empty Z k,empty Z k) := rfl

@[simp] theorem mem_positive₂ {a : R₂ Z k} :
    a ∈ positive₂ Z k ↔ coeff₂ Z k a (empty Z k,empty Z k) = 0 := Iff.rfl

def wordTotal {Z : Type} {k : ℕ} (p : Duo Z k) : ℕ :=
  p.1.val.length + p.2.val.length

theorem coeff₂_mul_zero {s t : ℕ} {a b : R₂ Z k}
    (ha : ∀ i, wordTotal i < s → coeff₂ Z k a i = 0)
    (hb : ∀ i, wordTotal i < t → coeff₂ Z k b i = 0)
    (w : Duo Z k) (hw : wordTotal w < s+t) : coeff₂ Z k (a*b) w = 0 :=
  ShuffleRing.Above.mul (s := s) (t := t) (a := a) (b := b) ha hb w hw

theorem coeff₂_pow_zero {s n : ℕ} {a : R₂ Z k}
    (ha : ∀ i, wordTotal i < s → coeff₂ Z k a i = 0)
    (w : Duo Z k) (hw : wordTotal w < n*s) : coeff₂ Z k (a^n) w = 0 :=
  ShuffleRing.Above.pow (s := s) (a := a) ha n w hw

theorem coeff₂_positive_pow {n : ℕ} {a : R₂ Z k} (ha : a ∈ positive₂ Z k ^ n)
    (w : Duo Z k) (hw : wordTotal w < n) : coeff₂ Z k a w = 0 :=
  ShuffleRing.positive_pow_le (table₂ Z k) n ha w hw

theorem positive₂_pow (Z : Type) [Fintype Z] (k : ℕ) : positive₂ Z k ^ (k+k+1) = ⊥ :=
  ShuffleRing.positive_pow_bot (table₂ Z k) fun i =>
    Nat.add_le_add i.1.property i.2.property

end LogRank.Square.Fast.Brook
