import ParityValVertical
/-! The second loop case, c = 1. A second place with β⁻¹ in its
maximal ideal detects the β^(N−1) term without any assumptions on N
modulo the characteristic. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K F : Type} [Field K] [Field F] [Algebra F K]
  {z t G E α β d : K} {n : ℕ}


theorem leading_term {Z u v : ℕ → K} (ht : Transcendental F β) (hβ : β≠0)
    (h : ∀ i, Z (i+1) = β*Z i+(β-1)*u i+v i)
    (hu : ∀ i, u i ∈ algebraicClosure F K) (hv : ∀ i, v i ∈ algebraicClosure F K)
    (h0 : Z 0=0) (hu0 : u 0=0) (hu1 : u 1=0) (hv1 : v 1=0)
    (hv0 : v 0≠0) (hn : 2≤n) : Z n≠0 := by
  have ht' : Transcendental F β⁻¹ := fun h' => ht (IsAlgebraic.inv_iff.mp h')
  obtain ⟨L,hL,P,hβ',hm⟩ := at_zero_place ht'
  have hz (j : ℕ) : P.Red (β⁻¹^(j+1)*Z (j+2) - v 0) 0 := by
    induction j with
    | zero =>
      rw [pow_one,h 1,h 0,h0,hu0,hu1,hv1]
      simp only [mul_zero,add_zero,zero_add,inv_mul_cancel_left₀ hβ,sub_self]
      exact P.red_zero
    | succ j ih =>
      have he : β⁻¹^(j+1+1)*Z (j+1+2) - v 0 =
          β⁻¹^(j+1)*Z (j+2) - v 0 +
          β⁻¹^(j+1)*((1-β⁻¹)*u (j+2)+β⁻¹*v (j+2)) := by
        rw [h (j+2),pow_succ _ (j+1)]
        generalize β⁻¹^(j+1)=w
        field_simp; ring
      rw [he]
      have hz' : P.Red (β⁻¹^(j+1)) 0 := by
        simpa only [zero_pow (Nat.succ_ne_zero j)] using hβ'.pow (j+1)
      have ha := (hz'.small_mul
        (P.V.toSubring.add_mem (P.V.toSubring.mul_mem (P.V.sub_mem P.V.one_mem hβ'.mem) (hm _ (hu (j+2))))
          (P.V.toSubring.mul_mem hβ'.mem (hm _ (hv (j+2))))))
      simpa only [zero_pow (Nat.succ_ne_zero j),zero_add] using ih.add ha
  intro he
  have hx := hz (n-2)
  rw [Nat.sub_add_cancel hn,he,mul_zero,zero_sub] at hx
  have hi := hm _ ((algebraicClosure F K).inv_mem ((algebraicClosure F K).neg_mem (hv 0)))
  exact neg_ne_zero.mpr hv0 (hx.not_unit hi)

theorem oblique_impossible (h : Spec F z t G α β) (hn : 2≤n)
    {x : Vec K} (hv : x.2.2=1) (hc : OnCut d x)
    (hd : d≠0) (had : d∈algebraicClosure F K)
    (hE : E≠0) (haE : E∈algebraicClosure F K)
    {r r' : K} (he : turns z t G x n=r • x)
    {p q : ℕ → K} (hp : ∀ j, p j∈algebraicClosure F K)
    (hq : ∀ j, q j∈algebraicClosure F K)
    (hfirst : hit G E (p 0) (q 0) x = 0)
    (hq₀ : q 0 ≠ 0) (hp₁ : p 1 = 0) (hq₁ : q 1 = 0)
    (hj : jet z t G E p q x n=r' • x) : False := by
  have hn' : 0<n := lt_of_lt_of_le (by decide : 0<2) hn
  obtain ⟨_,hb,ha,hna,hpow⟩ := cut_oblique h hn' hc hd (by rw [hv];exact one_ne_zero) he
  let C := algebraicClosure F K
  have hα : α∈C := algebraic_power F hn' hpow
  have hG : G∈C := mem_algebraicClosure_iff.mpr h.alg
  have hxc : x.2.2∈C := hv.symm ▸ C.one_mem
  have hxb : x.2.1∈C := by rw [show x.2.1=d*x.2.2 from hc];exact C.mul_mem had hxc
  have hxa : x.1∈C := by
    rw [(eq_div_iff h.gn).mpr ha]
    exact C.div_mem (C.mul_mem (C.sub_mem hα C.one_mem) hxb) hG
  have hp₀ : p 0≠0 := by
    intro h₀
    rw [hit,h₀,hv,mul_one,zero_mul,zero_div,zero_add] at hfirst
    exact div_ne_zero hq₀ hE hfirst
  let Z := fun i => cov β t (jet z t G E p q x i)/t
  let u := fun i => hit G E (p i) (q i) (turns z t G x i)
  let v := fun i => p i * (turns z t G x i).1
  have hu (i : ℕ) : u i ∈ C := by
    have h₁ := (oblique_formula h hb ha i).2
    unfold u hit
    rw [h₁,turns_third]
    exact C.add_mem (C.div_mem (C.mul_mem (hp i) (C.mul_mem (pow_mem hα i) hxb)) hG)
      (C.div_mem (C.mul_mem (hq i) hxc) haE)
  have hv' (i : ℕ) : v i ∈ C := by
    unfold v
    rw [(oblique_formula h hb ha i).1]
    exact C.mul_mem (hp i) (C.mul_mem (pow_mem hα i) hxa)
  have hZ := leading_term (Z:=Z) h.tr h.beta_ne (jet_cov h p q x) hu hv'
    (by simp [Z,jet,cov]) hfirst (by simp [hit,hp₁,hq₁]) (by simp [hp₁])
    (mul_ne_zero hp₀ hna) hn
  apply hZ
  unfold Z
  rw [hj]
  have hzero : cov β t (r' • x)=0 := by
    change (β-1)*(r'*x.1)+t*(r'*x.2.1)=0
    unfold cov at hb
    linear_combination r'*hb
  rw [hzero,zero_div]

#print axioms leading_term
#print axioms oblique_impossible

end MAIS.CoinLine.Parity.Val
