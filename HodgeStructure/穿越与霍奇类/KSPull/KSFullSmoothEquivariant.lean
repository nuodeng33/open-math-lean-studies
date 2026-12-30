import KSFullSmoothChern

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

theorem betaGauge {T D g : Pair → R2} (w : Pair)
    (t : analytic T) (d : regular D) (h : regular g) (u : ∀ x, IsUnit (g x))
    (m : ∀ z, T z*g z = g (z+w)*D z) (x v : Pair) :
    mix (chern g) v (x+w)*D x + anti D x v = D x*mix (chern g) v x := by
  have e := congrArg (fun f => anti f x v) (funext m)
  rw [antiMul t.real h,antiMul (h.translate w) d,antiTranslate,t.antiZero,zero_mul,
    add_zero] at e
  apply (u (x+w)).mul_left_cancel
  rw [mul_add,←mul_assoc,compatibleFrame _ u,←mul_assoc (g (x+w)) (D x),
      ←m,mul_assoc,compatibleFrame _ u,add_comm]
  exact e.symm

theorem betaModel {D : Pair → R2} {A : Pair → Pair → R2} {w : Pair}
    (p : ∀ x v, diff D x v + A v (x+w)*D x = D x*A v x) (x v : Pair) :
    mix A v (x+w)*D x + anti D x v = D x*mix A v x := by
  rw [mix,mix,anti,add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  have m := congrArg (fun t : R2 => I • t) (p x (I • v))
  rw [smul_add] at m
  rw [←p,←m]
  abel

theorem skewCovariance (A B U : R2) (u : Uᴴ * U = 1) (e : A*U = U*B) :
    skewPart A*U = U*skewPart B := by
  have v : U*Uᴴ=1 := mul_eq_one_comm.mp u
  have p := congrArg Matrix.conjTranspose e
  rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul] at p
  have t : Aᴴ * U = U*Bᴴ := by
    calc
      _ = U*(Uᴴ*Aᴴ)*U := by rw [←mul_assoc,v,one_mul]
      _ = _ := by rw [p,mul_assoc,mul_assoc,u,mul_one]
  rw [skewPart,skewPart,smul_mul_assoc,mul_smul_comm,sub_mul,mul_sub,e,t]

theorem skewDiff (A B : R2) : skewPart (A-B) = skewPart A-skewPart B := by
  rw [skewPart,skewPart,skewPart,Matrix.conjTranspose_sub,←smul_sub]
  congr 1
  abel

theorem frameLaw {T D g : Pair → R2} {A : Pair → Pair → R2}
    (w : Pair) (t : analytic T) (d : regular D) (h : regular g) (u : ∀ x, IsUnit (g x))
    (m : ∀ z, T z*g z = g (z+w)*D z) (k : ∀ z, (D z)ᴴ*D z = 1)
    (s : ∀ v x, (A v x)ᴴ = -A v x)
    (p : ∀ x v, diff D x v + A v (x+w)*D x = D x*A v x) (x v : Pair) :
    diff D x v + chern g v (x+w)*D x = D x*chern g v x := by
  have a := betaGauge w t d h u m x v
  have b := betaModel p x v
  have e : (mix (chern g) v (x+w)-mix A v (x+w))*D x =
      D x*(mix (chern g) v x-mix A v x) := by
    rw [sub_mul,mul_sub,←a,←b]
    abel
  have r := skewCovariance _ _ _ (k x) e
  have recovers (z : Pair) : skewPart (mix A v z) = A v z := extracts (s _ _) (s _ _)
  rw [skewDiff,skewDiff,recovers,recovers,responseMix,responseMix,
    ←chern,←chern,sub_mul,mul_sub] at r
  rw [eq_sub_iff_add_eq.mpr (p x v),add_comm]
  have e' := sub_eq_sub_iff_add_eq_add.mp r
  calc
    _ = chern g v (x+w)*D x + D x*A v x - A v (x+w)*D x := by abel
    _ = _ := by rw [e'];abel

end
end KSSmooth