import ParityValReduce
/-! Pole of the curvature parameter. One bounded readout survives as
the unique leading coordinate upon rescaling each subsequent step. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra F L]
  {z t d : K} {Z T a b c : L} {n : ℕ} {D G E : ℤ}
  {p q p' q' u v : ℕ → ℤ} {x : Vec K} {y : Vec L}


namespace Place
variable {P : Place K L} {δ : L} {r : K} {i j : ℕ}

theorem step_scaled (z t r : K) (G E p q : ℤ) (x : Vec K) :
    Val.step z t G E p q (r • x) = r • Val.step z t G E p q x := by
  simpa using step_affine z t G E p q x x r 0

theorem Common.scaled_hidden (H : Common P G E t T p q) (i : ℕ)
    (h : P.VRed (r • x) y) :
    P.Red ((r • Val.step z t G E (p i) (q i) x).2.1) (y.2.1+G*y.1) ∧
    P.Red ((r • Val.step z t G E (p i) (q i) x).2.2) y.2.2 := by
  rw [←step_scaled]
  have hu : P.Red (p i) (G:L) := by rw [←H.p₀ i]; exact P.red_int _
  have hv : P.Red (q i) (0:L) := by rw [←H.q₀ i]; exact P.red_int _
  exact ⟨h.2.1.add (hu.mul h.1),by simpa only [zero_mul,add_zero] using h.2.2.add (hv.mul h.1)⟩

theorem Common.scaled_step (H : Common P G E t T p q) (hz : z≠0) (hZ : P.Red z⁻¹ 0)
    (i : ℕ) (h : P.VRed (r • x) y) :
    P.VRed ((z⁻¹*r) • Val.step z t G E (p i) (q i) x) (y.1,0,0) := by
  obtain ⟨h₁,h₂⟩ := H.scaled_hidden (z:=z) i h
  rw [mul_smul]
  refine ⟨?_,hZ.small_mul h₁.mem,hZ.small_mul h₂.mem⟩
  rw [← step_scaled]
  change P.Red (z⁻¹*(z*(r • x).1 + t*Val.hit (G:K) E (p i) (q i) (r • x))) y.1
  rw [mul_add,inv_mul_cancel_left₀ hz]
  simpa only [add_zero] using h.1.add (hZ.small_mul (H.t₀.mul (H.hit _ _ h)).mem)

theorem Common.dominates (H : Common P G E t T p q) (hz : z≠0) (hZ : P.Red z⁻¹ 0)
    (h : P.VRed (r • Val.walk z t G E p q x i) (a,0,0)) (hij : i≤j) :
    ∃ k:K, P.VRed (k • Val.walk z t G E p q x j) (a,0,0) := by
  induction j,hij using Nat.le_induction with
  | base => exact ⟨r,h⟩
  | succ j _ ih =>
    obtain ⟨k,hk⟩ := ih
    exact ⟨z⁻¹*k,H.scaled_step hz hZ j hk⟩

theorem Common.pole_axis (H : Common P G E t T p q) (hz : z≠0) (hZ : P.Red z⁻¹ 0)
    (hd : P.Red d δ) (hn : 0<n) (hxa : P.VRed x (ua L))
    (he : OnCut d (Val.walk z t G E p q x n)) : False := by
  cases n with
  | zero => omega
  | succ m =>
    have h₀ : P.VRed ((1:K) • Val.walk z t G E p q x 0) ((1:L),0,0) := by
      rw [one_smul]
      exact hxa
    obtain ⟨k,hk⟩ := H.dominates hz hZ h₀ (Nat.zero_le m)
    obtain ⟨h₁,h₂⟩ := H.scaled_hidden (z:=z) m hk
    have h₃ : (k • Val.walk z t G E p q x (m+1)).2.1 =
        d*(k • Val.walk z t G E p q x (m+1)).2.2 := by
      simp only [Prod.smul_snd,Prod.smul_fst,smul_eq_mul]
      unfold OnCut at he
      rw [he,mul_left_comm]
    rw [Val.walk] at h₃
    rw [h₃] at h₁
    have hx := h₁.uniq (hd.mul h₂)
    exact H.g (by simpa using hx)

theorem Common.pole_line (H : Common P G E t T p q) (hz : z≠0) (hZ : P.Red z⁻¹ 0)
    (hd : P.Red d δ) (hn : 0<n) (he : OnCut d (Val.walk z t G E p q (ua K) n)) : False :=
  H.pole_axis hz hZ hd hn ⟨P.red_one,P.red_zero,P.red_zero⟩ he

#print axioms Common.pole_line
#print axioms Common.dominates

end Place
end MAIS.CoinLine.Parity.Val
