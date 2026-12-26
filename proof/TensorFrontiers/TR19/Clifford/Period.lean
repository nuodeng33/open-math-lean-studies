module

public import TensorFrontiers.TR19.Clifford.Four
public import TensorFrontiers.TR19.Clifford.Products

/-! The divisibility obstruction for real anticommuting complex structures. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open StructureCompetition.BinaryMode Module
open scoped RealInnerProductSpace Classical

namespace TensorFrontiers.TR19.Clifford

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]


variable {s : ℕ} {G : System s E} {V : Submodule ℝ E}

variable [FiniteDimensional ℝ E]

theorem eight_rank (h : 4 ≤ s) (hv : Invariant G V) : 8 ∣ finrank ℝ V := by
  have a := G.anti 0 1 (by omega) (by omega) (by decide)
  have b := G.anti 0 2 (by omega) (by omega) (by decide)
  have c := G.anti 1 2 (by omega) (by omega) (by decide)
  have t0 : Commute (G.t 0 1 2) (G.J 0) :=
    (comm_anti (Commute.refl _) a.symm).cc b.symm
  have t1 : Commute (G.t 0 1 2) (G.J 1) := (a.ca (Commute.refl _)).cc c.symm
  have flip : Anti (G.t 0 1 2) (G.J 3) := comm_anti
    ((G.anti 0 3 (by omega) (by omega) (by decide)).cc
      (G.anti 1 3 (by omega) (by omega) (by decide)))
    (G.anti 2 3 (by omega) (by omega) (by decide))
  have ht : Stable V (G.t 0 1 2) :=
    ((hv 0 (by omega)).mul (hv 1 (by omega))).mul (hv 2 (by omega))
  have he := fixed_rank ht (hv 3 (by omega)) (G.square_t (by omega)) flip (G.negSq 3 (by omega))
  have hc := quaternion_rank G (by omega : 0 < s) (by omega : 1 < s) (by decide)
    ((hv 0 (by omega)).fixed_of_commute t0) ((hv 1 (by omega)).fixed_of_commute t1)
  rw [he]
  exact Nat.mul_dvd_mul_left 2 hc

def tail (G : System (s+8) E) : System s E where
  J i := G.J (i+8)
  negSq _ h := G.negSq _ (by omega)
  skew _ h := G.skew _ (by omega)
  anti i j hi hj hne := G.anti _ _ (by omega) (by omega) (by omega)

/-- The supports 0123, 0145, 0246, 4567 have pairwise even intersections.
Generator 3, then 5, 6, 7 flips the next involution while preserving
the previous eigenspaces. -/
theorem sixteen_fold {G : System (s+8) E} (hv : Invariant G V) :
    ∃ W : Submodule ℝ E, Invariant (tail G) W ∧ finrank ℝ V = 16 * finrank ℝ W := by
  let V1 := fixed V (G.q 0 1 2 3)
  have p0 : Stable V (G.q 0 1 2 3) := by
    exact hv.q (by omega)
  have r0 : Stable V (G.J 3) := by
    exact hv _ (by omega)
  have eq0 : finrank ℝ V = 2 * finrank ℝ V1 :=
    fixed_rank p0 r0 (G.square_q (by omega)) (G.q_flip (by omega)) (G.negSq _ (by omega))
  let V2 := fixed V1 (G.q 0 1 4 5)
  have p1 : Stable V1 (G.q 0 1 4 5) := by
    refine Stable.fixed_of_commute ?_ (G.quartics (by omega) (by omega) (by decide))
    exact hv.q (by omega)
  have r1 : Stable V1 (G.J 5) := by
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    exact hv _ (by omega)
  have eq1 : finrank ℝ V1 = 2 * finrank ℝ V2 :=
    fixed_rank p1 r1 (G.square_q (by omega)) (G.q_flip (by omega)) (G.negSq _ (by omega))
  let V3 := fixed V2 (G.q 0 2 4 6)
  have p2 : Stable V2 (G.q 0 2 4 6) := by
    refine Stable.fixed_of_commute ?_ (G.quartics (by omega) (by omega) (by decide))
    refine Stable.fixed_of_commute ?_ (G.quartics (by omega) (by omega) (by decide))
    exact hv.q (by omega)
  have r2 : Stable V2 (G.J 6) := by
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    exact hv _ (by omega)
  have eq2 : finrank ℝ V2 = 2 * finrank ℝ V3 :=
    fixed_rank p2 r2 (G.square_q (by omega)) (G.q_flip (by omega)) (G.negSq _ (by omega))
  let V4 := fixed V3 (G.q 4 5 6 7)
  have p3 : Stable V3 (G.q 4 5 6 7) := by
    refine Stable.fixed_of_commute ?_ (G.quartics (by omega) (by omega) (by decide))
    refine Stable.fixed_of_commute ?_ (G.quartics (by omega) (by omega) (by decide))
    refine Stable.fixed_of_commute ?_ (G.quartics (by omega) (by omega) (by decide))
    exact hv.q (by omega)
  have r3 : Stable V3 (G.J 7) := by
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    exact hv _ (by omega)
  have eq3 : finrank ℝ V3 = 2 * finrank ℝ V4 :=
    fixed_rank p3 r3 (G.square_q (by omega)) (G.q_flip (by omega)) (G.negSq _ (by omega))
  refine ⟨V4,?_,?_⟩
  · intro i hi
    change Stable V4 (G.J (i+8))
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    refine Stable.fixed_of_commute ?_ (G.q_out (by omega))
    exact hv _ (by omega)
  omega

theorem dimension {s : ℕ} (G : System s E) (V : Submodule ℝ E) (hv : Invariant G V) :
    hrDim s ∣ finrank ℝ V := by
  match s with
  | 0 => exact one_dvd _
  | 1 => exact even_rank (hv 0 (by decide)) (G.negSq 0 (by decide))
  | 2 | 3 =>
    exact quaternion_rank G (by decide : 0 < _) (by decide : 1 < _)
      (by decide) (hv 0 (by decide)) (hv 1 (by decide))
  | 4 | 5 | 6 | 7 => exact eight_rank (by decide) hv
  | s + 8 =>
    obtain ⟨W,hW,hq⟩ := sixteen_fold hv
    rw [hrDim_add_eight,hq]
    exact Nat.mul_dvd_mul_left 16 (dimension (tail G) W hW)

end TensorFrontiers.TR19.Clifford
