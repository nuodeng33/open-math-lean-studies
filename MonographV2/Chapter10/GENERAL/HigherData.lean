import HigherGate
namespace MF01.General
open Polynomial
noncomputable section

structure HigherData where
  Y : P
  T : P
  A : R3
  B : R3
  Cc : R3

def higherY (F:P) (m k:ℕ) : P := recoverAt m F (k+1)
def higherFprev (F:P) (m k:ℕ) : P := recoverAt m F (k+2)
def higherRprev (F:P) (m k:ℕ) : P := higherFprev F m k-(higherY F m k)^2
def higherR (F:P) (m k:ℕ) : P := recoverAt m F (k+3)-(higherFprev F m k)^2

def higherData (F:P) (m k:ℕ) : HigherData :=
  let Y := higherY F m k
  let R := higherR F m k
  let T := recoverTSteps Y R (2^(k+1)) (2^(k+1))
  let π := projection3 (recoverFlags F m) k
  ⟨Y,T,π (higherRprev F m k),π (T^2),π (R+C 2*Y*T)⟩

theorem projection3_congr (N M:ℕ→P) (k:ℕ) (W:P)
    (h:∀ i≤k+1,N i=M i) : projection3 N k W=projection3 M k W := by
  have he : reduction N k W=reduction M k W := by
    unfold reduction
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (by have := Finset.mem_range.mp hi; omega)]
  funext i
  fin_cases i <;> simp [projection3,reducedCoeff_apply,he]

/-- All data of the higher gate are recovered from final coefficients.
The equations below hold for *every* canonical lift, including e=0. -/
theorem higherData_exact (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (k:ℕ) (hk:2≤k) (hkm:k+3≤m) :
    let D := higherData F m k
    let e := gateE d k
    let K := gateK u d k
    D.T=C e*K ∧
    D.A= -phi (canonicalFlag u d) k (gateD u d (k-1)) ∧
    D.B=e^2•phi (canonicalFlag u d) k K ∧
    (e≠0 → D.Cc=e^2•D.A-(e^2)⁻¹•D.B) := by
  dsimp only
  let Y := higherY F m k
  let Fp := higherFprev F m k
  let R := higherR F m k
  let Rp := higherRprev F m k
  let e := gateE d k
  let K := gateK u d k
  let T := C e*K
  let N := canonicalFlag u d
  let Δ := higherData F m k
  have hAdj : Y=squareRootRec Fp (2^(k+1)) := by
    unfold Y Fp higherY higherFprev
    simpa using recoverAt_adjacent m (k+2) (by omega) (by omega) F
  have hY : Y.natDegree=2^(k+1) ∧ Y.Monic := by rw [hAdj]; exact squareRootRec_degree_monic _ _
  have hR' := recovered_remainder u d m F h (k+3) (by omega) hkm
  have hRcap : R.natDegree<2^(k+2) := by simpa [R,higherR,higherFprev] using hR'.1
  have hRspace : R+gateD u d k^2∈canonicalSpace u d (k+2) := by simpa [R,higherR,higherFprev] using hR'.2
  have hp' := recovered_remainder u d m F h (k+2) (by omega) (by omega)
  have hRpcap : Rp.natDegree≤2^(k+1) := by
    apply le_of_lt
    simpa [Rp,higherRprev,higherFprev,higherY] using hp'.1
  have hRpspace : Rp+gateD u d (k-1)^2∈canonicalSpace u d (k+1) := by
    have hidx : k+2-3=k-1 := by omega
    rw [hidx] at hp'
    simpa [Rp,higherRprev,higherFprev,higherY] using hp'.2
  have hFtop := recovered_topPlus u d m F h (k+2) (by omega) (by omega)
  have hFp : Fp∈canonicalSpace u d (k+2) := by
    have he : Fp=canonicalFlag u d (k+2)+(Fp-canonicalFlag u d (k+2)) := by ring
    rw [he]
    exact canonicalSpace_add canonicalSpace_top (canonicalSpace_mono hFtop)
  have hYK : Y-C (Y.coeff 0)-canonicalFlag u d (k+1)=gateU u d (k-1) :=
    recovered_Y_U u d m F h k (by omega) (by omega)
  have hW : R+(C e*Y+K)^2∈canonicalSpace u d (k+2) := shifted_gate_remainder u d k Y R hYK hRspace
  have hK : K.natDegree≤2^k := canonicalSpace_degree (gateK_mem u d k (by omega))
  have hYeq : Y^2=Fp-Rp := by unfold Rp higherRprev Fp Y; ring
  have H7 := equation_seven u d k Y Fp R Rp K e hY.1 hRcap hRpcap hK hFp hW hYeq
  have hT0 : T.coeff 0=0 := by unfold T K; rw [coeff_C_mul,gateK_const,mul_zero]
  have hRcap' : R.natDegree<2^(k+1)+2^(k+1) := by rw [pow_succ (2:ℕ) (k+1)] at hRcap; omega
  have hT : Δ.T=T := by
    change recoverTSteps Y R (2^(k+1)) (2^(k+1))=T
    rw [recoverTSteps_eq Y R _ _ hY.2 hY.1 (Nat.two_pow_pos _) hRcap']
    exact recoverT_exact Y R T hY.2 H7.2 hT0
  have hπ (W:P) : projection3 (recoverFlags F m) k W=projection3 N k W := by
    apply projection3_congr
    intro i hi
    exact recoverFlags_exact u d m F h i (by omega)
  have hA : Δ.A=projection3 N k Rp := hπ _
  have hB : Δ.B=projection3 N k (T^2) := by
    change projection3 (recoverFlags F m) k (Δ.T^2)=_
    rw [hT,hπ]
  have hC : Δ.Cc=projection3 N k (R+C 2*Y*T) := by
    change projection3 (recoverFlags F m) k (R+C 2*Y*Δ.T)=_
    rw [hT,hπ]
  refine ⟨hT,hA.trans (actual_A u d k Rp _ hRpspace),hB.trans (actual_B N k K e),?_⟩
  intro he
  change Δ.Cc=e^2•Δ.A-(e^2)⁻¹•Δ.B
  rw [hC,hA,hB]
  exact equation_seven_projection u d k Y R Rp K e he H7.1

def recoverHigherD (F:P) (m k:ℕ) (positive:Bool) (i j:Fin 3) : P :=
  let D:=higherData F m k
  let e:=recoverScale positive D.A D.B D.Cc i j
  recoverD e D.Y D.T

theorem recoverHigherD_exact (u d:ℕ→ℕ→ℝ) (m:ℕ) (F:P) (h:topPlus u d m F)
    (k:ℕ) (hk:2≤k) (hkm:k+3≤m) (positive:Bool) (i j:Fin 3)
    (hm:minor (higherData F m k).A (higherData F m k).B i j≠0)
    (hs:if positive then 0<gateE d k else gateE d k<0) :
    recoverHigherD F m k positive i j=gateD u d k := by
  let Δ := higherData F m k
  let e := gateE d k
  let K := gateK u d k
  obtain ⟨hT,hA,hB,hC⟩ := higherData_exact u d m F h k hk hkm
  have he : e≠0 := nonzero_scale_from_minor Δ.A Δ.B (phi (canonicalFlag u d) k K) i j hm hB
  have hscale : recoverScale positive Δ.A Δ.B Δ.Cc i j=e := recoverScale_exact _ _ _ _ _ _ _ hm (hC he) hs
  unfold recoverHigherD
  dsimp only
  rw [hscale,hT,recoverD_exact he]
  exact gateD_in_Y_all u d k Δ.Y (recovered_Y_U u d m F h k (by omega) (by omega))

#print axioms higherData_exact
#print axioms recoverHigherD_exact
end
end MF01.General
