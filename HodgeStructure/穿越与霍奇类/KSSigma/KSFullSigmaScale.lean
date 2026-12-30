import KSFullSigmaPair

namespace KSDegree
open Complex KSSeed
noncomputable section

def periods : Period →+ Pair where
  toFun := displacement
  map_zero' := by simp [displacement]
  map_add' := displace

def dilation (n : ℕ) (h : 0<n) : Pair ≃L[ℂ] Pair :=
  LinearEquiv.toContinuousLinearEquiv {
    toFun p := (n:ℂ) • p
    invFun p := (n:ℂ)⁻¹ • p
    map_add' := smul_add _
    map_smul' := fun _ _ => smul_comm _ _ _
    left_inv := fun _ => inv_smul_smul₀ (by exact_mod_cast h.ne') _
    right_inv := fun _ => smul_inv_smul₀ (by exact_mod_cast h.ne') _ }

def times (n : ℕ) (hn : 0<n) : LatticeMap where
  matrix := dilation n hn
  indices := n • AddMonoidHom.id _
  preserves := by
    intro a
    change (n:ℂ) • periods a = periods (n • a)
    rw [map_nsmul,Nat.cast_smul_eq_nsmul]
  cofinite := ⟨n,hn,fun a => ⟨a,rfl⟩⟩

def join (M N : LatticeMap) : LatticeMap where
  matrix := N.matrix.trans M.matrix
  indices := M.indices.comp N.indices
  preserves := by intro a; simp [M.preserves,N.preserves]
  cofinite := by
    obtain ⟨u,hu,e⟩ := M.cofinite
    obtain ⟨v,hv,t⟩ := N.cofinite
    refine ⟨v*u,mul_pos hv hu,fun a => ?_⟩
    obtain ⟨b,r⟩ := e a
    obtain ⟨d,q⟩ := t b
    exact ⟨d,by rw [AddMonoidHom.comp_apply,q,map_nsmul,r,mul_smul]⟩

def detLine (M : LatticeMap) : Line :=
  ⟨M.factor,M.diagUnit,fun a => (M.factorAnalytic a).continuous,M.cocycle⟩

def phaseLog (m : ℤ) (z : ℂ) := -Real.pi * I * (m^2 * I + 2*m*z)

def normLog (M : LatticeMap) (a : Period) (x : Pair) :=
  phaseLog (M.indices a).2.2 (M.matrix x).2 - phaseLog (M.indices a).1.2 (M.matrix x).1

theorem normLogCont (M : LatticeMap) (a : Period) : Continuous (normLog M a) := by
  unfold normLog phaseLog
  fun_prop

theorem expNormLog (M : LatticeMap) (a : Period) (x : Pair) :
    Complex.exp (normLog M a x) = (detLine M).F a x := by
  rw [normLog,Complex.exp_sub]; rfl

def pairIndex (u v : Gaussian) : ℤ := u.1*v.2-u.2*v.1

theorem normIndex (M : LatticeMap) (a b : Period) :
    (detLine M).D a b =
      pairIndex (M.indices a).2 (M.indices b).2 - pairIndex (M.indices a).1 (M.indices b).1 := by
  apply Line.cancelD
  rw [←(detLine M).direction a b (normLogCont M a) (normLogCont M b)
        (expNormLog M a) (expNormLog M b) 0]
  simp only [Line.cross,normLog,zero_add,map_zero,M.preserves,Prod.fst_zero,Prod.snd_zero]
  unfold phaseLog displacement pairIndex c
  push_cast
  ring

def U (j : Bool) (n : ℕ) (hn : 0<n) := join (before j) (times n hn)

theorem coverDegrees (j : Bool) (n : ℕ) (hn : 0<n) :
    (detLine (U j n hn)).dx = 0 ∧ (detLine (U j n hn)).dy = (n:ℤ)^2 := by
  rw [Line.dx,Line.dy,normIndex,normIndex]
  cases j <;>
    simp [U,join,times,before,change,integerShear,act,initial,X,XI,Y,YI,pairIndex]
  all_goals ring

theorem midDegrees (j : Bool) :
    (detLine (mid j)).dx = 0 ∧ (detLine (mid j)).dy = 1 := by
  rw [Line.dx,Line.dy,normIndex,normIndex]
  cases j <;> norm_num [mid,change,integerShear,act,middle,X,XI,Y,YI,pairIndex]

end
end KSDegree