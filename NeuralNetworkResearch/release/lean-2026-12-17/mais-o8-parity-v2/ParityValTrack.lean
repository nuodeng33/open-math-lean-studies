import ParityValPoleLine
import ParityValFinite
/-! A pole forces every readout of a normalized return to vanish in the
residue. A violation would produce a pure readout at the final time. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra F L]
  {z t d : K} {Z T a b c : L} {n : ℕ} {D G E : ℤ}
  {p q p' q' u v : ℕ → ℤ} {x : Vec K} {y : Vec L}


namespace Place
variable {P : Place K L} {δ : L} {r : K} {i j : ℕ}

theorem Common.no_dominant (H : Common P G E t T p q) (hz : z≠0) (hZ : P.Red z⁻¹ 0)
    (hx : P.VRed x (a,b,1)) (hl : Returns z t G E p q x n) (hij : i≤n)
    (h : P.VRed (r • Val.walk z t G E p q x i) (1,0,0)) : False := by
  obtain ⟨k,hk⟩ := H.dominates hz hZ h hij
  obtain ⟨r',hr'⟩ := hl
  obtain ⟨c,hc⟩ := hx.multiple hk (.inr rfl) ⟨k*r',by rw [hr',mul_smul]⟩
  have hc' : (0:L)=c*1 := congrArg (fun z : Vec L => z.2.2) hc
  rw [mul_one] at hc'
  rw [←hc',zero_smul] at hc
  exact one_ne_zero (show (1:L)=0 from congrArg Prod.fst hc)

theorem Common.readout_small (H : Common P G E t T p q) (hz : z≠0) (hZ : P.Red z⁻¹ 0)
    (hx : P.VRed x (a,b,1)) (hl : Returns z t G E p q x n) (hi : i<n)
    (hb : (Val.walk z t G E p q x i).2.1∈P.V)
    (hc : (Val.walk z t G E p q x i).2.2∈P.V) :
    P.Red (Val.walk z t G E p q x i).1 0 := by
  let w := Val.walk z t G E p q x i
  change P.Red w.1 0
  by_contra h
  have hinv : w.1⁻¹∈P.V := by
    by_contra hn
    have hh := P.inv_zero_of_out hn
    rw [inv_inv] at hh
    exact h hh
  have hne : w.1≠0 := by
    intro hh
    exact h (by rw [hh]; exact P.red_zero)
  obtain ⟨u,hu⟩ := P.reduce (P.V.toSubring.mul_mem hinv hb)
  obtain ⟨v,hv⟩ := P.reduce (P.V.toSubring.mul_mem hinv hc)
  have he : P.VRed (w.1⁻¹ • w) (1,u,v) :=
    ⟨by change P.Red (w.1⁻¹*w.1) 1; rw [inv_mul_cancel₀ hne];exact P.red_one,hu,hv⟩
  exact H.no_dominant hz hZ hx hl (Nat.succ_le_of_lt hi) (H.scaled_step hz hZ i he)

theorem Common.track (H : Common P G E t T p q) (hz : z≠0) (hZ : P.Red z⁻¹ 0)
    (hx : P.VRed x (a,b,1)) (hl : Returns z t G E p q x n) (hn : 0<n) (hi : i≤n) :
    P.VRed (Val.walk z t G E p q x i) (0,b,1) := by
  have h0 := H.readout_small hz hZ hx hl hn hx.2.1.mem hx.2.2.mem
  induction i with
  | zero => exact ⟨h0,hx.2⟩
  | succ i ih =>
    have hw := ih (Nat.le_of_succ_le hi)
    have hh := H.scaled_hidden (z:=z) (r:=1) i (x:=Val.walk z t G E p q x i) (y:=(0,b,1))
      (by rw [one_smul];exact hw)
    simp only [one_smul,mul_zero,add_zero] at hh
    refine ⟨?_,hh⟩
    rcases hi.eq_or_lt with he|hlt
    · obtain ⟨r,hr⟩ := hl
      have hh' : P.Red (Val.walk z t G E p q x (i+1)).2.2 1 := hh.2
      rw [←he] at hr
      rw [hr] at hh' ⊢
      have hh0 : P.Red x.1 0 := h0
      have hc : x.2.2≠0 := hx.2.2.ne one_ne_zero
      have hr' := hh'.div hx.2.2 one_ne_zero
      change P.Red (r*x.2.2/x.2.2) _ at hr'
      rw [mul_div_cancel_right₀ _ hc] at hr'
      simpa only [mul_zero] using hr'.mul hh0
    · exact H.readout_small hz hZ hx hl hlt hh.1.mem hh.2.mem

theorem Common.first_readout (H : Common P G E t T p q) (hz : z≠0) (hZ : P.Red z⁻¹ 0)
    (hx : P.VRed x (a,b,1)) (hl : Returns z t G E p q x n) (hn : 0<n) :
    P.Red (z*x.1) (-(T*b)) := by
  have h1 := (H.track hz hZ hx hl hn (Nat.succ_le_of_lt hn)).1
  have h2 := H.hit (p 0) (q 0) hx
  have h3 : P.Red (Val.hit (G:K) E (p 0) (q 0) x) b := by
    simpa only [Val.hit,H.p₀,H.q₀,zero_mul,zero_div,add_zero,mul_div_cancel_left₀ _ H.g] using h2
  change P.Red (z*x.1+t*Val.hit (G:K) E (p 0) (q 0) x) 0 at h1
  simpa only [add_sub_cancel_right,zero_sub] using h1.sub (H.t₀.mul h3)

#print axioms Common.track
#print axioms Common.first_readout

end Place
end MAIS.CoinLine.Parity.Val
