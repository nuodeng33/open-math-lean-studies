import SixBoxAffineGeneric
import SixCentralRequiredGeometry
import SixCalibratedPhysical
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

def sixCentralScale (d : SixBoxAffine) (v : Fin 38→ℝ) : ℝ :=
  -(-d.input v 11)^(1/3:ℝ)

theorem sixCentralScale_continuous (d : SixBoxAffine) : Continuous (sixCentralScale d) :=
  ((Real.continuous_rpow_const (q:=1/3) (by norm_num)).comp
    (d.input_continuous 11).neg).neg

theorem sixCentralScale_guard (d : SixBoxAffine) (T0 T1:ℝ)
    (h0 : 0<T0) (h1 : 0<T1) (v : Fin 38→ℝ)
    (hlo : -T1^3<d.input v 11) (hhi : d.input v 11< -T0^3) :
    sixCentralScale d v<0 ∧ (sixCentralScale d v)^3=d.input v 11 ∧
      T0 < |sixCentralScale d v| ∧ |sixCentralScale d v| < T1 := by
  have hneg : 0< -d.input v 11 := by linarith [pow_pos h0 3]
  let A := (-d.input v 11)^(1/3:ℝ)
  have hA : 0<A := Real.rpow_pos_of_pos hneg _
  have hp : A^3= -d.input v 11 := by
    dsimp [A]
    rw [←Real.rpow_mul_natCast hneg.le]
    norm_num
  have hT : sixCentralScale d v= -A := rfl
  have hAlo : T0<A := by
    by_contra! h
    have hp' : A^3≤T0^3 := pow_le_pow_left₀ hA.le h _
    linarith
  have hAhi : A<T1 := by
    by_contra! h
    have hp' : T1^3≤A^3 := pow_le_pow_left₀ h1.le h _
    linarith
  rw [hT,abs_neg,abs_of_pos hA]
  refine ⟨neg_neg_of_pos hA,?_,hAlo,hAhi⟩
  rw [show (-A)^3= -(A^3) by ring,hp,neg_neg]

/-- Exact central exterior raw chart, shared by all original signed
intervals. The q row retains its true signed four-corner radius. -/
def sixCentralRaw (d : SixBoxAffine) (ell : Fin 26→ℝ) (v : Fin 38→ℝ)
    (j : Fin 26) : ℝ := ell j*(sixCentralScale d v)^sixTau00ExtWeight j

theorem sixCentralRaw_bound (d : SixBoxAffine) (ell H : Fin 26→ℝ)
    (T0 T1 l r q0 : ℝ)
    (h0 : 0≤T0)
    (hrows : ∀ j:Fin 26,j.val≠3→|ell j|≤H j)
    (hq : l≤ell 3 ∧ ell 3≤r)
    (hcenter : ∀ j:Fin 26,j.val≠3→d.extCenter j=0)
    (hrad : ∀ j:Fin 26,j.val≠3→d.extRadius j=H j*T1^sixTau00ExtWeight j)
    (hcq : d.extCenter 3=q0)
    (hrq : sixCentralCornerRadius l r T0 T1 q0≤d.extRadius 3)
    (v : Fin 38→ℝ) (hTlo : T0≤|sixCentralScale d v|) (hThi : |sixCentralScale d v|≤T1)
    (j : Fin 26) : |sixCentralRaw d ell v j-d.extCenter j|≤d.extRadius j := by
  by_cases h : j.val=3
  · have hj : j=3 := Fin.ext h
    subst j
    unfold sixCentralRaw
    rw [show sixTau00ExtWeight (3:Fin 26)=2 by decide +kernel,hcq]
    exact (sixCentral_q_radius _ _ _ _ _ _ _ hq.1 hq.2 h0 hTlo hThi).trans hrq
  · rw [hcenter j h,sub_zero,hrad j h]
    exact sixCentral_required_row _ _ _ _ _ (hrows j h) hThi

/-- One exact original central box consumer. No duplicated graph or
fixed-point algebra. The finite input and residual checks remain explicit. -/
theorem sixCentral_chart_from_affine (d : SixBoxAffine) (a : Fin 33→ℝ) (c γ : ℝ)
    (T0 T1 l r q0 : ℝ) (H : Fin 26→ℝ)
    (hg : γ^2=1) (h32 : a 32=1) (h31 : a 31=0) (h30 : a 30=0) (h29 : a 29=1)
    (hT0 : 0<T0) (hT1 : 0<T1)
    (hguard : ∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→-T1^3<d.input v 11 ∧ d.input v 11< -T0^3)
    (hshape : ∀ j:Fin 26,∀ k:Fin 38,k.val≠j.val→d.aQ (12+j.val) k.val=0)
    (hpos : ∀ j,0<d.extRadius j) (hden : d.den≠0)
    (hInv : ∀ i j:Fin 12,(∑ k,d.Bint i k*d.Cint k j)%1009=if i=j then 1 else 0)
    (hp : ∀ i:Fin 12,0<(d.rQ i:ℝ))
    (hTarget : ∀ j:Fin 26,j.val≠3→|sixTau00TargetExterior a c j|≤H j)
    (hq : l≤sixTau00TargetExterior a c 3 ∧ sixTau00TargetExterior a c 3≤r)
    (hcenter : ∀ j:Fin 26,j.val≠3→d.extCenter j=0)
    (hrad : ∀ j:Fin 26,j.val≠3→d.extRadius j=H j*T1^sixTau00ExtWeight j)
    (hcq : d.extCenter 3=q0)
    (hrq : sixCentralCornerRadius l r T0 T1 q0≤d.extRadius 3)
    (hm : ∀ v:Fin 38→ℝ,(∀ j,|v j|≤1)→∀ i:Fin 12,
      |(d.Breal.mulVec (fun j => evalGraphReal sixTauOps (d.input v) sixTauEnds[j.val]!)) i-
        (d.rQ i:ℝ)*rightPart (m:=26) (n:=12) v i|<(d.rQ i:ℝ)) :
    Computes (inputs ℝ) 6 (decodeSlots ((X:P)^2+C c) (C γ*X) a) := by
  let ell:=sixTau00TargetExterior a c
  let raw:=sixCentralRaw d ell
  have hrawcont (j:Fin 26) : Continuous (fun v=>raw v j) :=
    continuous_const.mul ((sixCentralScale_continuous d).pow _)
  have hrawbound (v:Fin 38→ℝ) (hv:∀ j,|v j|≤1) (j:Fin 26) :
      |raw v j-d.extCenter j|≤d.extRadius j := by
    have hg0:=hguard v hv
    have hs:=sixCentralScale_guard d T0 T1 hT0 hT1 v hg0.1 hg0.2
    exact sixCentralRaw_bound d ell H T0 T1 l r q0 hT0.le hTarget hq
      hcenter hrad hcq hrq v hs.2.2.1.le hs.2.2.2.le j
  obtain ⟨v,hv,he,hz⟩:=d.joint_root sixTauOps (fun j=>sixTauEnds[j.val]!) hden hInv hp
    (d.req raw) (d.req_continuous raw hrawcont) (d.req_bound raw hpos hrawbound) hm
  let R:=sixCentralScale d v
  let y:=d.input v
  have hh:=hguard v hv
  have hs:=sixCentralScale_guard d T0 T1 hT0 hT1 v hh.1 hh.2
  have hR:R≠0:=ne_of_lt hs.1
  have ht:y 11=γ^2*R^3:=by rw [hg,one_mul];exact hs.2.1.symm
  have hk:y 37= -c*γ^2*R^4:=by
    have h:=d.exterior_at_joint hshape hpos raw v he (25:Fin 26)
    change y 37=ell 25*R^sixTau00ExtWeight 25 at h
    rw [show sixTau00ExtWeight (25:Fin 26)=4 by decide +kernel,
      show ell 25= -c from sixTau00TargetExterior_kap _ _] at h
    simpa [hg] using h
  have hslots(i:Fin 25):y (12+i.val)=sixNormSlots R a (sixTauExternalSlot i):=by
    have h:=d.exterior_at_joint hshape hpos raw v he (Fin.castLE (by decide:25≤26) i)
    change y (12+i.val)=ell (Fin.castLE (by decide:25≤26) i)*
      R^sixTau00ExtWeight (Fin.castLE (by decide:25≤26) i) at h
    rw [show ell (Fin.castLE (by decide:25≤26) i)=a (sixTauExternalSlot i) from
      sixTau00TargetExterior_slot _ _ _,←sixTauExternal_weight i] at h
    exact h
  have hroot(i:Fin 12):sixTauActualResidual y i=0 :=
    (sixTauGraph_actual_residual _ _ (sixTau_realizes _) i).symm.trans (hz i)
  exact sixTau_calibrated_graph_computes a y R c γ hR h32 h31 h30 h29 ht hk hslots hroot

#print axioms sixCentralScale_guard
#print axioms sixCentralRaw_bound
#print axioms sixCentral_chart_from_affine
end
end ChapterSixVolume
