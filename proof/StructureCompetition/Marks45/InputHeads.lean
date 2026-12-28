module

public import StructureCompetition.Marks45.Head
public import StructureCompetition.Marks45.Fourth

/-!
# Head rows of the two physical prefix polynomials and the real arms

NIL-SECANT-44-CHECK.md §7. The estimates depend only on the centered
quartic and the degree cap on U. They hold on the full polynomial
extension, also at vanishing pivot or discriminant.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

variable {t U f g : ℝ[X]} {m n : ℕ}

theorem cap_add (h : f.natDegree ≤ n) (e : g.natDegree ≤ n) :
    (f+g).natDegree ≤ n := (natDegree_add_le ..).trans (max_le h e)

theorem cap_sub (h : f.natDegree ≤ n) (e : g.natDegree ≤ n) :
    (f-g).natDegree ≤ n := (natDegree_sub_le ..).trans (max_le h e)

theorem cap_const (a : ℝ) (h : f.natDegree ≤ n) :
    (C a*f).natDegree ≤ n := (natDegree_C_mul_le ..).trans h

theorem cap_mul (h : f.natDegree ≤ n) (e : g.natDegree ≤ m) :
    (f*g).natDegree ≤ n+m := natDegree_mul_le.trans (Nat.add_le_add h e)

theorem cap_pow (k : ℕ) (h : f.natDegree ≤ n) : (f^k).natDegree ≤ k*n := by
  rw [natDegree_pow]
  exact Nat.mul_le_mul_left _ h

structure Inputs (t U : ℝ[X]) : Prop where
  quartic : Head 4 t
  linear : U.natDegree ≤ 1

theorem physical_inputs (a b c τ : ℝ) :
    Inputs (X^4+C a*X^2+C b*X+C c) (C τ*X) :=
  ⟨physical_head _ _ _,cap_const _ natDegree_X.le⟩

theorem Inputs.octic (h : Inputs t U) (w : Eleven) : Head 8 (H t U w) := by
  have ha := cap_mul (cap_const (w 0) h.linear) h.quartic.cap
  have hb := cap_mul (cap_const (w 3) (cap_pow 2 h.linear)) h.quartic.cap
  have hc := cap_const (w 6) (cap_pow 3 h.linear)
  exact ((h.quartic.square.add (ha.trans (by decide))).add hb).add (hc.trans (by decide))

theorem Inputs.twelve (h : Inputs t U) (w : Eleven) : Head 12 (T t U w) := by
  have ht : Head 12 (t^3) := by rw [pow_succ];exact h.quartic.square.mul h.quartic
  have he (a b : ℝ) : (C a*t^2+C b*t).natDegree ≤ 8 :=
    cap_add (cap_const _ h.quartic.square.cap) (cap_const _ (h.quartic.cap.trans (by decide)))
  have hf (a b : ℝ) : (C a*t+C b).natDegree ≤ 4 :=
    cap_add (cap_const _ h.quartic.cap) (by rw [natDegree_C];decide)
  exact ((ht.add ((cap_mul h.linear (he _ _)).trans (by decide))).add
    (cap_mul (cap_pow 2 h.linear) (he _ _))).add
      ((cap_mul (cap_pow 3 h.linear) (hf _ _)).trans (by decide))

theorem Inputs.shortN (h : Inputs t U) (d : Thirteen) :
    (Marks45.shortN t U d).natDegree ≤ 4 :=
  cap_add (cap_add (cap_const _ h.quartic.cap) (cap_const _ (h.linear.trans (by decide))))
    (cap_const _ ((cap_pow 2 h.linear).trans (by decide)))

theorem Inputs.shortM (h : Inputs t U) (d : Thirteen) :
    (Marks45.shortM t U d).natDegree ≤ 4 :=
  cap_const _ (cap_add (cap_add (cap_const _ h.quartic.cap)
    (cap_const _ (h.linear.trans (by decide)))) (cap_const _ ((cap_pow 2 h.linear).trans (by decide))))

theorem Inputs.left (h : Inputs t U) (w : Eleven) (d : Thirteen) : Head 8 (N t U w d) :=
  (h.octic w).add ((h.shortN d).trans (by decide))

theorem Inputs.right (h : Inputs t U) (w : Eleven) (d : Thirteen) : Head 12 (M t U w d) :=
  (h.twelve w).add ((h.shortM d).trans (by decide))

end
end StructureCompetition.Marks45
