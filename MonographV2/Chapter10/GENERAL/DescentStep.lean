import SquareRootRec
namespace MF01.General
open Polynomial
noncomputable section

theorem canonicalSpace_const (u d:ℕ→ℕ→ℝ) (j:ℕ) (c:ℝ) :
    C c∈canonicalSpace u d j := by
  exact ⟨c,0,by simp⟩

theorem canonicalSpace_sum (u d:ℕ→ℕ→ℝ) (j:ℕ) (a:Fin (j+1)→ℝ) :
    (∑ i,C (a i)*canonicalFlag u d i)∈canonicalSpace u d j := by
  exact ⟨0,a,by simp⟩

theorem degree_lt_of_top_zero {W:P} {n:ℕ} (hn:0<n)
    (hle:W.natDegree≤n) (h0:W.coeff n=0) : W.natDegree<n := by
  apply lt_of_le_of_ne hle
  intro he
  have hz : W=0 := by
    apply leadingCoeff_eq_zero.mp
    rw [← coeff_natDegree,he,h0]
  rw [hz,natDegree_zero] at he
  omega

def gateU (u d:ℕ→ℕ→ℝ) (j:ℕ) : P :=
  ∑ i:Fin (j+2),C (u (j+3) i)*canonicalFlag u d i

def gateD (u d:ℕ→ℕ→ℝ) (j:ℕ) : P :=
  ∑ i:Fin (j+2),C (d (j+3) i)*canonicalFlag u d i

theorem gateU_mem (u d:ℕ→ℕ→ℝ) (j:ℕ) : gateU u d j∈canonicalSpace u d (j+1) :=
  canonicalSpace_sum u d _ _

theorem gateD_mem (u d:ℕ→ℕ→ℝ) (j:ℕ) : gateD u d j∈canonicalSpace u d (j+1) :=
  canonicalSpace_sum u d _ _

theorem canonicalFlag_difference (u d:ℕ→ℕ→ℝ) (j:ℕ) :
    let W := (canonicalFlag u d (j+2)+gateU u d j)^2-gateD u d j^2
    W-canonicalFlag u d (j+3)∈canonicalSpace u d (j+2) := by
  let W := (canonicalFlag u d (j+2)+gateU u d j)^2-gateD u d j^2
  change W-canonicalFlag u d (j+3)∈_
  have he : canonicalFlag u d (j+3) =
      W-C (W.coeff 0)-∑ i:Fin (j+3),C (W.coeff (2^i.val))*canonicalFlag u d i := by
    rw [canonicalFlag]
    rfl
  rw [he]
  refine ⟨W.coeff 0,fun i => W.coeff (2^i.val),?_⟩
  ring

/-- Original (4)–(5) descending step: from the actual canonical gate and
a top-plus-earlier-span output, recover precisely the next square root
and the required remainder identity. -/
theorem canonical_descent_step (u d:ℕ→ℕ→ℝ) (j:ℕ) (F L:P)
    (hF:F=canonicalFlag u d (j+3)+L) (hL:L∈canonicalSpace u d (j+2)) :
    let Q := squareRootRec F (2^(j+2))
    let R := F-Q^2
    Q - canonicalFlag u d (j+2)∈canonicalSpace u d (j+1) ∧
    R.natDegree<2^(j+2) ∧ R+gateD u d j^2∈canonicalSpace u d (j+2) := by
  let V := canonicalFlag u d (j+2)
  let U := gateU u d j
  let D := gateD u d j
  let M := V+U
  let W := M^2-D^2
  let E := F-M^2+D^2
  have hW := canonicalFlag_difference u d j
  have hE : E∈canonicalSpace u d (j+2) := by
    have he : E=L-(W-canonicalFlag u d (j+3)) := by unfold E W; rw [hF]; ring
    rw [he]
    exact canonicalSpace_sub hL hW
  have hU := canonicalSpace_degree (gateU_mem u d j)
  have hD : D.natDegree≤2^(j+1) := canonicalSpace_degree (gateD_mem u d j)
  have hV : V.natDegree=2^(j+2) ∧ V.Monic := canonicalFlag_degree_monic u d _
  have hpow : (2:ℕ)^(j+1)<2^(j+2) := by rw [pow_succ (2:ℕ) (j+1)]; have := Nat.two_pow_pos (j+1); omega
  have hUM : U.natDegree<V.natDegree := by rw [hV.1]; exact hU.trans_lt hpow
  have hM : M.natDegree=2^(j+2) := (natDegree_add_eq_left_of_natDegree_lt hUM).trans hV.1
  have hmM : M.Monic := hV.2.add_of_left (degree_lt_degree hUM)
  have hDsq : (D^2).natDegree≤2^(j+2) := by rw [natDegree_pow,pow_succ]; omega
  let H := F-M^2
  have hH : H.natDegree≤2^(j+2) := by
    have he : H=E-D^2 := by unfold H E; ring
    rw [he]
    exact (natDegree_sub_le _ _).trans (max_le (canonicalSpace_degree hE) hDsq)
  let β : ℝ := H.coeff (2^(j+2))/2
  let Q := M+C β
  have hn : 0<(2:ℕ)^(j+2) := Nat.two_pow_pos _
  have hconst : (C β).natDegree<M.natDegree := by rw [hM]; simp
  have hQ : Q.natDegree=2^(j+2) := (natDegree_add_eq_left_of_natDegree_lt hconst).trans hM
  have hmQ : Q.Monic := hmM.add_of_left (degree_lt_degree hconst)
  have heR : F-Q^2=H-C (2*β)*M-C (β^2) := by
    unfold Q H
    rw [map_mul,C_ofNat,map_pow]
    ring
  have hRM : (C (2*β)*M).natDegree≤2^(j+2) := natDegree_mul_le.trans (by rw [natDegree_C,hM]; simp)
  have hRcap : (F-Q^2).natDegree≤2^(j+2) := by
    rw [heR]
    exact (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le hH hRM)) (by simp))
  have hRtop : (F-Q^2).coeff (2^(j+2))=0 := by
    rw [heR,coeff_sub,coeff_sub,coeff_C_mul,← hM,hmM.coeff_natDegree,hM]
    have hz : (C (β^2)).coeff (2^(j+2))=0 := coeff_eq_zero_of_natDegree_lt (by rw [natDegree_C]; exact hn)
    rw [hz]
    unfold β
    ring
  have hR : (F-Q^2).natDegree<2^(j+2) := degree_lt_of_top_zero hn hRcap hRtop
  have hrecover : squareRootRec F (2^(j+2))=Q := squareRootRec_exact F Q _ hmQ hQ hR
  dsimp only
  rw [hrecover]
  refine ⟨?_,hR,?_⟩
  · have he : Q-V=U+C β := by unfold Q M; ring
    change Q-V∈_
    rw [he]
    exact canonicalSpace_add (gateU_mem u d j) (canonicalSpace_const u d _ β)
  · have hMmem : M∈canonicalSpace u d (j+2) :=
      canonicalSpace_add canonicalSpace_top (canonicalSpace_mono (gateU_mem u d j))
    have he : F-Q^2+D^2=E-C (2*β)*M-C (β^2) := by rw [heR]; unfold H E; ring
    change F-Q^2+D^2∈_
    rw [he]
    exact canonicalSpace_sub (canonicalSpace_sub hE (canonicalSpace_smul hMmem _))
      (canonicalSpace_const u d _ _)

#print axioms canonical_descent_step
end
end MF01.General
