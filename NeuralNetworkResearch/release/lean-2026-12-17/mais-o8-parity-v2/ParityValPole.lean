import ParityValThird
/-! The nonvanishing pole jet survives to the end of the common
length. No bounded order, norm or completeness argument is necessary. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra F L]
  {z t d : K} {Z T a b c : L} {n : ℕ} {D G E : ℤ}
  {p q p' q' u v : ℕ → ℤ} {x : Vec K} {y : Vec L}


namespace Place
variable {P : Place K L} {δ : L} {r : K} {i j : ℕ}

theorem Common.shift_grows (H : Common P G E t T p q) (H' : Common P G E t T p' q')
    (hz : z≠0) (hZ : P.Red z⁻¹ 0) (hn : 3≤n) (hx : P.VRed x (a,δ,1))
    (hl : Returns z t G E p' q' x n)
    (h₃ : P.VRed (Val.shift z t G E p q p' q' u v x 3) (c,0,0)) :
    ∃ r:K, P.VRed (r • Val.shift z t G E p q p' q' u v x n) (c,0,0) := by
  have hh (i : ℕ) (hlo : 3 ≤ i) (hi : i≤n) :
      ∃ r:K, r∈P.V ∧ P.VRed (r • Val.shift z t G E p q p' q' u v x i) (c,0,0) := by
    induction i,hlo using Nat.le_induction with
    | base => exact ⟨1,P.V.one_mem,by rw [one_smul];exact h₃⟩
    | succ i _ ih =>
      obtain ⟨k,hk,hw⟩ := ih (Nat.le_of_succ_le hi)
      have hW := H'.track hz hZ hx hl (by omega) (Nat.le_of_succ_le hi)
      have hstep := H.scaled_step hz hZ i hw
      have hm := hZ.small_mul hk
      have hf : P.VRed (t*Val.hit (G:K) E (u i) (v i) (Val.walk z t G E p' q' x i),
          (u i:K)*(Val.walk z t G E p' q' x i).1,(v i:K)*(Val.walk z t G E p' q' x i).1)
          (T*Val.hit (G:L) E (u i) (v i) (0,δ,1),(u i:L)*0,(v i:L)*0) :=
        ⟨H.t₀.mul (H.hit _ _ hW),(P.red_int _).mul hW.1,(P.red_int _).mul hW.1⟩
      refine ⟨z⁻¹*k,hm.mem,?_⟩
      rw [Val.shift,shiftStep,smul_add]
      have he := hstep.add (hf.smul hm)
      rw [zero_smul,add_zero] at he
      exact he
  obtain ⟨k,_,hk⟩ := hh n hn le_rfl
  exact ⟨k,hk⟩

theorem Common.pole_loop (H : Common P G E t T p q) (H' : Common P G E t T p' q')
    (hz : z≠0) (hZ : P.Red z⁻¹ 0) (ht : Transcendental F T) (hd : P.Red d δ)
    (hδ : δ≠0) (had : δ∈algebraicClosure F L) (hn : 3≤n)
    (hD : (D:K)≠0) (hp : ∀ j, p j=p' j+D*u j) (hq : ∀ j, q j=q' j+D*v j)
    (hv : (v 0:L)≠0) (hu₁ : u 1=0) (hv₁ : v 1=0)
    (hfirst : Val.hit (G:K) E (u 0) (v 0) x=0)
    (hx : OnCut d x) (ha : x.1=1)
    (hl : Returns z t G E p q x n) (hl' : Returns z t G E p' q' x n) : False := by
  obtain ⟨k,y,hy,hname⟩ := normalize hd ha hx
  have hcut : OnCut d (k • x) := by
    change k*x.2.1=d*(k*x.2.2)
    rw [show x.2.1=d*x.2.2 from hx,mul_left_comm]
  have hyc := hy.cut hd hcut
  rcases hname with ⟨h₁,h₂⟩|h₂
  · obtain ⟨r,hr⟩ := hl.scale k
    have hb : y.2.1=0 := by rw [show y.2.1=δ*y.2.2 from hyc,h₂,mul_zero]
    have he : y=ua L := Prod.ext h₁ (Prod.ext hb h₂)
    apply H.pole_axis hz hZ hd (by omega : 0<n) (by rw [←he];exact hy) (x:=k • x)
    rw [hr]
    change r*(k • x).2.1=d*(r*(k • x).2.2)
    rw [show (k • x).2.1=d*(k • x).2.2 from hcut,mul_left_comm]
  · have he : y=(y.1,δ,1) := Prod.ext rfl (Prod.ext
      (by rw [show y.2.1=δ*y.2.2 from hyc,h₂,mul_one]) h₂)
    have hx' : P.VRed (k • x) (y.1,δ,1) := by rw [←he];exact hy
    have hf : Val.hit (G:K) E (u 0) (v 0) (k • x)=0 := by
      unfold Val.hit at hfirst ⊢
      simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
      linear_combination k*hfirst
    have hu₀ : (u 0:L)≠0 := by
      have hh := H.hit (u 0) (v 0) hx'
      rw [hf] at hh
      have hv' := hh.uniq P.red_zero
      intro he'
      simp only [Val.hit,he',zero_mul,zero_div,zero_add,mul_one] at hv'
      exact div_ne_zero hv H.e hv'
    have ht₃ := H.third H' hz hZ (by omega : 2≤n) hx' (hl'.scale k) hu₁ hv₁ hf
    obtain ⟨s,hs⟩ := H.shift_grows H' hz hZ hn hx' (hl'.scale k) ht₃
    obtain ⟨r,hr⟩ := shift_multiple hp hq hD (hl.scale k) (hl'.scale k)
    obtain ⟨c,hc⟩ := hx'.multiple hs (.inr rfl) ⟨s*r,by rw [hr,mul_smul]⟩
    have hc' : (0:L)=c*1 := congrArg (fun z : Vec L => z.2.2) hc
    rw [mul_one] at hc'
    rw [←hc',zero_smul] at hc
    exact third_nonzero ht had hδ hu₀ G E v (congrArg Prod.fst hc)

#print axioms Common.pole_loop

end Place
end MAIS.CoinLine.Parity.Val
