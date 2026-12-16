import ParityValTrack
/-! Three steps of the polarized orbit in the pole case. The coefficient
of degree two cannot cancel the linear term, because the latter belongs
to the algebraic constant field after division by the parameter. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra F L]
  {z t d : K} {Z T a b c : L} {n : ℕ} {D G E : ℤ}
  {p q p' q' u v : ℕ → ℤ} {x : Vec K} {y : Vec L}


namespace Place
variable {P : Place K L} {δ : L} {r : K} {i j : ℕ}

def secondCoef (t : K) (G E p q u v : ℤ) :=
  t*((p:K)*(u:K)/G+(q:K)*(v:K)/E)

theorem exact_second (hu : u 1=0) (hv : v 1=0) (hf : Val.hit (G:K) E (u 0) (v 0) x=0)
    (z t : K) (p q p' q' : ℕ → ℤ) :
    Val.shift z t G E p q p' q' u v x 2 =
      (secondCoef t G E (p 1) (q 1) (u 0) (v 0)*x.1,
       (u 0:K)*x.1,(v 0:K)*x.1) := by
  have h₁ : Val.shift z t G E p q p' q' u v x 1 =
      (0,(u 0:K)*x.1,(v 0:K)*x.1) := by
    simp [Val.shift,Val.walk,shiftStep,Val.step,hf]
  rw [show (2:ℕ)=1+1 from rfl,Val.shift,h₁,hu,hv]
  simp only [shiftStep,Val.step,secondCoef,Val.hit,Int.cast_zero]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

theorem Common.third (H : Common P G E t T p q) (H' : Common P G E t T p' q')
    (hz : z≠0) (hZ : P.Red z⁻¹ 0) (hn : 2≤n)
    (hx : P.VRed x (a,δ,1)) (hl : Returns z t G E p' q' x n)
    (hu : u 1=0) (hv : v 1=0) (hf : Val.hit (G:K) E (u 0) (v 0) x=0) :
    P.VRed (Val.shift z t G E p q p' q' u v x 3)
      ((T*(u 0:L))*(-(T*δ))+T*((u 2:L)*δ/G+(v 2:L)/E),0,0) := by
  have hn' : 0<n := by omega
  let R := secondCoef t G E (p 1) (q 1) (u 0) (v 0)
  have hr : P.Red R (T*(u 0:L)) := by
    have hh := H.t₀.mul ((((P.red_int (p 1)).mul (P.red_int (u 0))).div (P.red_int G) H.g).add
      (((P.red_int (q 1)).mul (P.red_int (v 0))).div (P.red_int E) H.e))
    simpa only [H.p₀,H.q₀,zero_mul,zero_div,add_zero,mul_div_cancel_left₀ _ H.g] using hh
  let w := Val.shift z t G E p q p' q' u v x 2
  have hw : w = (R*x.1,(u 0:K)*x.1,(v 0:K)*x.1) := exact_second hu hv hf z t p q p' q'
  have ha := (H'.track hz hZ hx hl hn' (Nat.zero_le n)).1
  change P.Red x.1 0 at ha
  have hh : P.VRed w (0,0,0) := by
    rw [hw]
    exact ⟨by simpa using hr.mul ha,by simpa using (P.red_int (u 0)).mul ha,
      by simpa using (P.red_int (v 0)).mul ha⟩
  have h₀ : P.Red (z*w.1) ((T*(u 0:L))*(-(T*δ))) := by
    rw [hw]
    change P.Red (z*(R*x.1)) _
    rw [mul_left_comm]
    exact hr.mul (H'.first_readout hz hZ hx hl hn')
  have hstep : P.VRed (Val.step z t G E (p 2) (q 2) w)
      ((T*(u 0:L))*(-(T*δ)),0,0) := by
    have hsrc := H.hit (p 2) (q 2) hh
    have hb := H.scaled_hidden (z:=z) (r:=1) 2 (y:=(0,0,0)) (x:=w) (by rw [one_smul];exact hh)
    simp only [one_smul,mul_zero,add_zero] at hb
    refine ⟨?_,hb⟩
    simpa only [Val.hit,mul_zero,zero_div,zero_add,add_zero] using h₀.add (H.t₀.mul hsrc)
  have hW := H'.track hz hZ hx hl hn' hn
  have hF : P.VRed (t*Val.hit (G:K) E (u 2) (v 2) (Val.walk z t G E p' q' x 2),
      (u 2:K)*(Val.walk z t G E p' q' x 2).1,(v 2:K)*(Val.walk z t G E p' q' x 2).1)
      (T*((u 2:L)*δ/G+(v 2:L)/E),0,0) :=
    ⟨by simpa only [Val.hit,mul_one] using H.t₀.mul (H.hit (u 2) (v 2) hW),
      by simpa only [mul_zero] using (P.red_int (u 2)).mul hW.1,
      by simpa only [mul_zero] using (P.red_int (v 2)).mul hW.1⟩
  have he := hstep.add hF
  simp only [Prod.mk_add_mk,zero_add] at he
  exact he

theorem third_nonzero (ht : Transcendental F T)
    (had : δ∈algebraicClosure F L) (hd : δ≠0) (hu : (u 0:L)≠0) (G E : ℤ) (v : ℕ → ℤ) :
    (T*(u 0:L))*(-(T*δ))+T*((u 2:L)*δ/G+(v 2:L)/E)≠0 := by
  intro he
  have ht0 : T≠0 := by rintro rfl;exact ht (isAlgebraic_zero ..)
  have eq : T = ((u 2:L)*δ/G+(v 2:L)/E)/((u 0:L)*δ) := by
    apply (eq_div_iff (mul_ne_zero hu hd)).mpr
    apply mul_left_cancel₀ ht0
    linear_combination -he
  apply ht
  let C := algebraicClosure F L
  rw [eq,←mem_algebraicClosure_iff]
  exact C.div_mem (C.add_mem (C.div_mem (C.mul_mem (intCast_mem _ _) had) (intCast_mem _ _))
    (C.div_mem (intCast_mem _ _) (intCast_mem _ _))) (C.mul_mem (intCast_mem _ _) had)

#print axioms Common.third
#print axioms third_nonzero

end Place
end MAIS.CoinLine.Parity.Val
