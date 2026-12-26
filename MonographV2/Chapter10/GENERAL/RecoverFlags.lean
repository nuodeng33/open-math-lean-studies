import GlobalDescent
namespace MF01.General
open Polynomial
noncomputable section

def redFlagLinear (N:ℕ→P) (j:ℕ) : P→ₗ[ℝ] P :=
  LinearMap.id - (lcoeff ℝ 0).smulRight 1 -
    ∑ i:Fin j, (lcoeff ℝ (2^i.val)).smulRight (N i)

theorem redFlag_apply (N:ℕ→P) (j:ℕ) (W:P) :
    redFlagLinear N j W = W-C (W.coeff 0)-∑ i:Fin j,C (W.coeff (2^i.val))*N i := by
  simp [redFlagLinear,LinearMap.smulRight_apply,smul_eq_C_mul]

theorem redFlag_const (N:ℕ→P) (j:ℕ) (c:ℝ) : redFlagLinear N j (C c)=0 := by
  rw [redFlag_apply]
  have hsum : (∑ i:Fin j,C ((C c).coeff (2^i.val))*N i)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    simp [coeff_C]
  rw [hsum,coeff_C_zero,sub_self,sub_zero]

theorem redFlag_basis (u d:ℕ→ℕ→ℝ) (j i:ℕ) (hi:i<j) :
    redFlagLinear (canonicalFlag u d) j (canonicalFlag u d i)=0 := by
  rw [redFlag_apply,canonicalFlag_constant,map_zero,sub_zero]
  let q : Fin j := ⟨i,hi⟩
  rw [Finset.sum_eq_single q]
  · have hq : (canonicalFlag u d i).coeff (2^q.val)=1 := by
      change (canonicalFlag u d i).coeff (2^i)=1
      simp [canonicalFlag_pivot u d i i le_rfl]
    simp [hq,q]
  · intro l _ hne
    have hlne : l.val≠i := fun e=>hne (Fin.ext e)
    by_cases hli : l.val ≤ i
    · simp [canonicalFlag_pivot u d i l hli,hlne]
    · have H := canonicalFlag_degree_monic u d i
      have hz : (canonicalFlag u d i).coeff (2^l.val)=0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [H.1]; exact Nat.pow_lt_pow_right (by decide : 1<2) (by omega))
      simp [hz]
  · simp

theorem redFlag_top (u d:ℕ→ℕ→ℝ) (j:ℕ) :
    redFlagLinear (canonicalFlag u d) j (canonicalFlag u d j)=canonicalFlag u d j := by
  rw [redFlag_apply,canonicalFlag_constant,map_zero,sub_zero]
  have hz : (∑ i:Fin j,C ((canonicalFlag u d j).coeff (2^i.val))*canonicalFlag u d i)=0 := by
    apply Finset.sum_eq_zero
    intro i _
    have hlt : i.val<j := i.isLt
    simp [canonicalFlag_pivot u d j i hlt.le,hlt.ne]
  rw [hz,sub_zero]

theorem redFlag_kills_space {u d:ℕ→ℕ→ℝ} {j:ℕ} (hj:0<j) {W:P}
    (h:W∈canonicalSpace u d (j-1)) : redFlagLinear (canonicalFlag u d) j W=0 := by
  obtain ⟨c,a,rfl⟩ := h
  rw [map_add,redFlag_const,zero_add,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [← smul_eq_C_mul,map_smul,redFlag_basis u d j i (by omega),smul_zero]

theorem redFlag_recovered (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (j:ℕ) (hj:2≤j) (hjm:j≤m) :
    redFlagLinear (canonicalFlag u d) j (recoverAt m F j)=canonicalFlag u d j := by
  have hmem := recovered_topPlus u d m F h j hj hjm
  have he : recoverAt m F j=canonicalFlag u d j+(recoverAt m F j-canonicalFlag u d j) := by ring
  nth_rw 1 [he]
  rw [map_add,redFlag_top,redFlag_kills_space (by omega) hmem,add_zero]

/-- Flag recovered from the output only, using deterministic square roots
and previous recovered polynomials rather than any lift's coordinates. -/
def recoverFlags (F:P) (m:ℕ) : (j:ℕ)→P
  | 0=>X
  | 1=>X^2
  | 2=>X^4
  | j+3=>
    let W := recoverAt m F (j+3)
    W-C (W.coeff 0)-∑ i:Fin (j+3),C (W.coeff (2^i.val))*recoverFlags F m i
termination_by j=>j
decreasing_by omega

theorem recoverFlags_exact (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (j:ℕ) (hj:j≤m) :
    recoverFlags F m j=canonicalFlag u d j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|j
    · simp [recoverFlags,canonicalFlag]
    · simp [recoverFlags,canonicalFlag]
    · simp [recoverFlags,canonicalFlag]
    · rw [recoverFlags]
      dsimp only
      have hsum : (∑ i:Fin (j+3), C ((recoverAt m F (j+3)).coeff (2^i.val))*recoverFlags F m i) =
        ∑ i:Fin (j+3), C ((recoverAt m F (j+3)).coeff (2^i.val))*canonicalFlag u d i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ih i (by omega) (by omega)]
      rw [hsum,← redFlag_apply]
      exact redFlag_recovered u d m F h (j+3) (by omega) hj

variable {P₀ : Type*} [NormedAddCommGroup P₀] [NormedSpace ℝ P₀]

theorem recoverFlags_smooth {F:P₀→P} (hF:CoeffSmooth F) (m j:ℕ) :
    CoeffSmooth (fun p=>recoverFlags (F p) m j) := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases j with _|_|_|j
    · simpa only [recoverFlags] using coeffSmooth_const (P₀:=P₀) X
    · simpa only [Nat.zero_add,recoverFlags] using coeffSmooth_const (P₀:=P₀) (X^2)
    · simpa only [Nat.zero_add,Nat.reduceAdd,recoverFlags] using coeffSmooth_const (P₀:=P₀) (X^4)
    · let W := fun p=>recoverAt m (F p) (j+3)
      have hW : CoeffSmooth W := recoverAt_smooth hF m (j+3)
      simp only [recoverFlags]
      change CoeffSmooth (fun p=>W p-C ((W p).coeff 0)-∑ i:Fin (j+3), C ((W p).coeff (2^i.val))*recoverFlags (F p) m i)
      exact coeffSmooth_sub (coeffSmooth_sub hW (coeffSmooth_C (hW 0)))
        (coeffSmooth_sum _ (fun i _=>coeffSmooth_mul (coeffSmooth_C (hW _)) (ih i (by omega))))

#print axioms recoverFlags_exact
#print axioms recoverFlags_smooth
end
end MF01.General
