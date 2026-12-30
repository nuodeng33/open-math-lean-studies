import KSFullTagCombine

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

abbrev Input := Period × Pair

def phase (j : Bool) (u : Input) := -2*KSDegree.normLog (mid j) u.1 u.2

theorem phaseExp (j : Bool) (a : Period) (x : Pair) :
    Complex.exp (phase j (a,x)) = ((mid j).factor a x)⁻¹ ^ 2 := by
  have e : Complex.exp (KSDegree.normLog (mid j) a x) = (mid j).factor a x :=
    KSDegree.expNormLog _ _ _
  rw [phase,show (-2:ℂ)*KSDegree.normLog (mid j) a x =
      -(KSDegree.normLog (mid j) a x+KSDegree.normLog (mid j) a x) by ring,
    Complex.exp_neg,Complex.exp_add,e,mul_inv,pow_two]

theorem phaseZero (j : Bool) : phase j 0 = 0 := by
  simp [phase,KSDegree.normLog,KSDegree.phaseLog]

theorem phaseNeg (j : Bool) (u : Input) : phase j (-u) = phase j u := by
  simp [phase,KSDegree.normLog,KSDegree.phaseLog]

theorem phaseSplit (j : Bool) (a : Period) (x t : Pair) :
    phase j (a,x+t) = phase j (a,x)+(phase j (a,t)-phase j (a,0)) := by
  simp only [phase,KSDegree.normLog,KSDegree.phaseLog,map_zero,map_add,Prod.fst_add,
     Prod.snd_add,Prod.fst_zero,Prod.snd_zero]
  ring

theorem phaseAdd (j : Bool) (a b : Period) (x : Pair) :
    phase j (a+b,x)-phase j (a+b,0) =
      phase j (a,x)-phase j (a,0)+(phase j (b,x)-phase j (b,0)) := by
  simp only [phase,KSDegree.normLog,KSDegree.phaseLog,map_zero,map_add,Prod.fst_add,
     Prod.snd_add,Prod.fst_zero,Prod.snd_zero,Int.cast_add]
  ring

theorem onePhase (f : Input →+ ℤ) (g : Input →+ ℂ) (x w a b : Input) :
    let Q := fun z => KSDegree.phaseLog (f z) (g z)
    Q x + Q w - Q a - Q b =
      Q (x+w-a)+Q (x-w-b)-Q (x-a-b)-Q (w-a+b) := by
  simp only [KSDegree.phaseLog,map_add,map_sub,Int.cast_add,Int.cast_sub]
  ring

theorem exchange (j : Bool) (x w a b : Input) :
    phase j x + phase j w - phase j a - phase j b =
      phase j (x+w-a) + phase j (x-w-b) - phase j (x-a-b) - phase j (w-a+b) := by
  let M := mid j
  let f : Input →+ Period := M.indices.comp (AddMonoidHom.fst _ _)
  let g : Input →+ Pair := M.matrix.toLinearEquiv.toLinearMap.toAddMonoidHom.comp
    (AddMonoidHom.snd _ _)
  let k : Input →+ ℤ := (AddMonoidHom.snd _ _).comp ((AddMonoidHom.fst _ _).comp f)
  let r : Input →+ ℤ := (AddMonoidHom.snd _ _).comp ((AddMonoidHom.snd _ _).comp f)
  let l : Input →+ ℂ := (AddMonoidHom.fst _ _).comp g
  let t : Input →+ ℂ := (AddMonoidHom.snd _ _).comp g
  let Q := fun u => -2*(KSDegree.phaseLog (r u) (t u)-KSDegree.phaseLog (k u) (l u))
  change Q x + Q w - Q a - Q b = Q (x+w-a) + Q (x-w-b) - Q (x-a-b) - Q (w-a+b)
  have h := onePhase k l x w a b
  have u := onePhase r t x w a b
  unfold Q
  dsimp only at h u
  linear_combination 2*h-2*u

end
end KSVeil