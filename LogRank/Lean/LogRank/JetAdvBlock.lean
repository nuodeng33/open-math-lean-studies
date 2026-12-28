module

public import LogRank.JetAdvCost

/-! Apply one two-factor test independently in each auxiliary coordinate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Jet

open Finset Matrix Moment
variable {Z : Type} {d : ℕ}

variable {K H L I : Type}

open scoped Classical in
def advBlock (D : Matrix K (H × L) ℝ) (I : Type) :
    Matrix (K × I) (H × (L × I)) ℝ :=
  Matrix.of fun q p => if q.2 = p.2.2 then D q.1 (p.1,p.2.1) else 0

def advPart (v : H × (L × I) → ℝ) (i : I) (s : H × L) : ℝ := v (s.1,s.2,i)

theorem adv_block_apply [Fintype H] [Fintype L] [Fintype I] (D : Matrix K (H × L) ℝ)
    (v : H × (L × I) → ℝ) (k : K) (i : I) :
    (advBlock D I *ᵥ v) (k,i) = (D *ᵥ advPart v i) k := by
  classical
  simp [advBlock,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul,advPart]

theorem adv_block_trans [Fintype K] [Fintype I] (D : Matrix K (H × L) ℝ)
    (P : Matrix K I ℝ) (a : H) (b : L) (i : I) :
    ((advBlock D I)ᵀ *ᵥ flat P) (a,b,i) = (Dᵀ *ᵥ P.col i) (a,b) := by
  classical
  simp [advBlock,mulVec,dotProduct,Fintype.sum_prod_type,ite_mul,flat]

variable [Fintype K] [Fintype H] [Fintype L] [Fintype I]

theorem adv_block_test (D : Matrix K (H × L) ℝ) (v : H × (L × I) → ℝ) :
    test (advBlock D I) v = ∑ i, test D (advPart v i) := by
  simp only [test,dotProduct,Fintype.sum_prod_type,adv_block_apply]
  rw [sum_comm]

theorem adv_block_short {D : Matrix K (H × L) ℝ} (hd : Contractive D)
    (I : Type) [Fintype I] : Contractive (advBlock D I) := by
  intro v
  rw [adv_block_test]
  apply (sum_le_sum (s := univ) fun i _ => hd (advPart v i)).trans_eq
  simp only [dotProduct,Fintype.sum_prod_type,advPart]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem adv_block_probe (D : Matrix K (H × L) ℝ) (R : Matrix H H ℝ) (w : L × I → ℝ) :
    probe (advBlock D I) R w = ∑ i, probe D R (fun b => w (b,i)) := by
  simp only [probe,adv_block_test]
  exact sum_comm

theorem adv_block_probe_le (D : Matrix K (H × L) ℝ) (R : Matrix H H ℝ) {a : ℝ}
    (h : ∀ w, probe D R w ≤ a * (w ⬝ᵥ w)) (w : L × I → ℝ) :
    probe (advBlock D I) R w ≤ a * (w ⬝ᵥ w) := by
  rw [adv_block_probe]
  apply (sum_le_sum (s := univ) fun i _ => h (fun b => w (b,i))).trans_eq
  rw [← Finset.mul_sum]
  simp only [dotProduct,Fintype.sum_prod_type]
  rw [sum_comm]

end LogRank.Jet
