module

public import Batteries.Tactic.OpenPrivate
public import O5QuadraticLift
public import O5QuadraticInverse
public import O5LieAsymptotic

@[expose] public section

open MAIS.SelectionEnergy (firstWeight secondWeight outputWeight)

/-! The augmented polynomial vector field is the exact field of the
inverse-time physical trajectory on the positive side. -/
open MAIS.SelectionRadial MvPolynomial Set Filter
open scoped Topology
namespace MAIS.O5Regular
noncomputable section
variable {G I : Type} [Group G] [Fintype G] [DecidableEq G] [Fintype I] [DecidableEq I]

omit [Group G] [DecidableEq G] [DecidableEq I] in
theorem hasDerivAt_qPathLogits (p : ℝ → Params I G) {v : Params I G} {t : ℝ}
    (h : HasDerivAt p v t) (a b c : G) :
    HasDerivAt (fun s => quadraticLogits (p s) a b c) (quadraticDLogits (p t) v a b c) t := by
  have hu (i : I) : HasDerivAt (fun s => (p s).1 i a) (v.1 i a) t :=
    (firstWeight i a).hasFDerivAt.comp_hasDerivAt t h
  have hb (i : I) : HasDerivAt (fun s => (p s).2.1 i b) (v.2.1 i b) t :=
    (secondWeight i b).hasFDerivAt.comp_hasDerivAt t h
  have hc (i : I) : HasDerivAt (fun s => (p s).2.2 i c) (v.2.2 i c) t :=
    (outputWeight i c).hasFDerivAt.comp_hasDerivAt t h
  unfold quadraticLogits quadraticDLogits
  refine HasDerivAt.fun_sum (fun i _ => ?_)
  simpa only [Nat.cast_ofNat,show (2:ℕ)-1=1 by decide,pow_one,Pi.add_apply,Pi.pow_apply,Pi.mul_apply] using (((hu i).fun_add (hb i)).fun_pow 2).fun_mul (hc i)

theorem hasDerivAt_quadState {rate : ℝ} {p : ℝ → Params I G} {s : ℝ}
    (hp : HasDerivAt p ((2*rate)⁻¹ • quadraticRegularField (s,p s)) s) (k : QuadAxis I G) :
    HasDerivAt (fun t => quadState t (p t) k)
      (eval (quadState s (p s)) (quadraticLiftField rate k)) s := by
  let v := (2*rate)⁻¹ • quadraticRegularField (s,p s)
  have hLog (a b c : G) := hasDerivAt_qPathLogits p hp a b c
  have hExp (a b c : G) : HasDerivAt (fun t => Real.exp (t^3 * quadraticLogits (p t) a b c))
      (eval (quadState s (p s)) (expDerivativePoly (I:=I) rate a b c)) s := by
    have h := (((hasDerivAt_id s).pow 3).mul (hLog a b c)).exp
    rw [eval_expDerivativePoly]
    simpa [id_eq,mul_comm] using h
  rcases k with u | (⟨j,i,a⟩ | (⟨a,b,c⟩ | ⟨a,b⟩))
  · simpa [quadState,quadraticLiftField] using hasDerivAt_id' s
  · have hu : HasDerivAt (fun t => (p t).1 i a) (v.1 i a) s :=
      (firstWeight i a).hasFDerivAt.comp_hasDerivAt s hp
    have hv : HasDerivAt (fun t => (p t).2.1 i a) (v.2.1 i a) s :=
      (secondWeight i a).hasFDerivAt.comp_hasDerivAt s hp
    have hw : HasDerivAt (fun t => (p t).2.2 i a) (v.2.2 i a) s :=
      (outputWeight i a).hasFDerivAt.comp_hasDerivAt s hp
    simp only [quadState,quadraticLiftField,eval_inverseParamPoly]
    fin_cases j
    · simpa [parameterAt,v] using hu
    · simpa [parameterAt,v] using hv
    · simpa [parameterAt,v] using hw
  · exact hExp a b c
  · have hSum := HasDerivAt.fun_sum (u := (Finset.univ : Finset G)) (fun c _ => hExp a b c)
    have hPos : 0 < ∑ c : G, Real.exp (s^3 * quadraticLogits (p s) a b c) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hi := hSum.inv hPos.ne'
    simp only [quadState,quadraticLiftField,eval_reciprocalDerivativePoly]
    convert hi using 1
    simp only [eval_expDerivativePoly,div_eq_mul_inv,inv_pow]
    ring

theorem physical_polynomial_lift {rate : ℝ} (hr : 0 < rate)
    {p : ℝ → Params I G} (hp : QuadraticPath rate p) {s : ℝ} (hs : 0 < s) (hs' : s < 1)
    (k : QuadAxis I G) :
    HasDerivAt (fun t => quadState t (quadraticInverseParams (2*rate) p t) k)
      (eval (quadState s (quadraticInverseParams (2*rate) p s)) (quadraticLiftField rate k)) s := by
  apply hasDerivAt_quadState
  have h := hasDerivAt_quadraticInverseParams hr hp hs hs'
  rw [quadraticR_factor,smul_smul] at h
  have he : (2*rate*s^2)⁻¹*s^2 = (2*rate)⁻¹ := by field_simp
  rwa [he] at h

end
end MAIS.O5Regular
#print axioms MAIS.O5Regular.physical_polynomial_lift
