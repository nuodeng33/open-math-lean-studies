import ParityValShift
import ParityValOblique
/-! Specialize both the ordinary orbit and its divided difference. The
integrality of the two return scalars is a consequence, not an input. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Val
open IsLocalRing Polynomial
variable {K L F : Type} [Field K] [Field L] [Field F] [Algebra F L]
  {z t d : K} {Z T a b c : L} {n : ℕ} {D G E : ℤ}
  {p q p' q' u v : ℕ → ℤ} {x : Vec K} {y : Vec L}


namespace Place
variable {P : Place K L}

def VRed (P : Place K L) (x : Vec K) (y : Vec L) :=
  P.Red x.1 y.1 ∧ P.Red x.2.1 y.2.1 ∧ P.Red x.2.2 y.2.2

theorem VRed.uniq {y' : Vec L} (h : P.VRed x y) (h' : P.VRed x y') : y=y' :=
  Prod.ext (h.1.uniq h'.1) (Prod.ext (h.2.1.uniq h'.2.1) (h.2.2.uniq h'.2.2))

theorem VRed.smul (h : P.VRed x y) (hr : P.Red t T) : P.VRed (t • x) (T • y) :=
  ⟨hr.mul h.1,hr.mul h.2.1,hr.mul h.2.2⟩

theorem VRed.add {x' : Vec K} {y' : Vec L} (h : P.VRed x y) (h' : P.VRed x' y') :
    P.VRed (x+x') (y+y') := ⟨h.1.add h'.1,h.2.1.add h'.2.1,h.2.2.add h'.2.2⟩

theorem VRed.cut {δ : L} (h : P.VRed x y) (hd : P.Red d δ) (hc : OnCut d x) : OnCut δ y :=
  h.2.1.uniq (by rw [show x.2.1=d*x.2.2 from hc];exact hd.mul h.2.2)

theorem VRed.multiple {x' : Vec K} {y' : Vec L} (h : P.VRed x y) (h' : P.VRed x' y')
    (hn : y.1 = 1 ∨ y.2.2 = 1) (he : ∃r:K, x'=r • x) : ∃s:L, y'=s • y := by
  obtain ⟨r,rfl⟩ := he
  have hr : ∃ s, P.Red r s := by
    rcases hn with hn|hn
    · have h₁ : y.1≠0 := by rw [hn];exact one_ne_zero
      have he := h'.1.div h.1 h₁
      change P.Red (r*x.1/x.1) _ at he
      rw [mul_div_cancel_right₀ _ (h.1.ne h₁)] at he
      exact ⟨_,he⟩
    · have h₁ : y.2.2≠0 := by rw [hn];exact one_ne_zero
      have he := h'.2.2.div h.2.2 h₁
      change P.Red (r*x.2.2/x.2.2) _ at he
      rw [mul_div_cancel_right₀ _ (h.2.2.ne h₁)] at he
      exact ⟨_,he⟩
  obtain ⟨s,hs⟩ := hr
  exact ⟨s,h'.uniq (h.smul hs)⟩

structure Common (P : Place K L) (G E : ℤ) (t : K) (T : L) (p q : ℕ → ℤ) : Prop where
  g : (G:L)≠0
  e : (E:L)≠0
  t₀ : P.Red t T
  p₀ : ∀ j, (p j:L)=(G:L)
  q₀ : ∀ j, (q j:L)=0

theorem Common.hit (H : Common P G E t T p q) (u v : ℤ) (h : P.VRed x y) :
    P.Red (Val.hit (G:K) E u v x) (Val.hit (G:L) E u v y) :=
  (((P.red_int u).mul h.2.1).div (P.red_int G) H.g).add
    (((P.red_int v).mul h.2.2).div (P.red_int E) H.e)

theorem Common.step (H : Common P G E t T p q) (hz : P.Red z Z) (i : ℕ) (h : P.VRed x y) :
    P.VRed (Val.step z t G E (p i) (q i) x) (rot Z T G y) := by
  have hu : P.Red (p i) (G:L) := by rw [←H.p₀ i]; exact P.red_int _
  have hv : P.Red (q i) (0:L) := by rw [←H.q₀ i]; exact P.red_int _
  have hr := H.hit (p i) (q i) h
  simp only [Val.hit,H.p₀,H.q₀,zero_mul,zero_div,add_zero,mul_div_cancel_left₀ _ H.g] at hr
  refine ⟨(hz.mul h.1).add (H.t₀.mul hr),h.2.1.add (hu.mul h.1),?_⟩
  simpa only [zero_mul,add_zero] using h.2.2.add (hv.mul h.1)

theorem Common.walk (H : Common P G E t T p q) (hz : P.Red z Z) (n : ℕ) (h : P.VRed x y) :
    P.VRed (Val.walk z t G E p q x n) (turns Z T G y n) := by
  induction n with
  | zero => exact h
  | succ j ih => exact H.step hz j ih

theorem Common.shift (H : Common P G E t T p q) (H' : Common P G E t T p' q')
    (hz : P.Red z Z) (u v : ℕ → ℤ) (n : ℕ) (h : P.VRed x y) :
    P.VRed (Val.shift z t G E p q p' q' u v x n)
      (jet Z T G E (fun i => (u i:L)) (fun i => (v i:L)) y n) := by
  induction n with
  | zero => exact ⟨P.red_zero,P.red_zero,P.red_zero⟩
  | succ j ih =>
    have hw := H'.walk hz j h
    have hu := H.step hz j ih
    rw [Val.shift,jet]
    exact hu.add (y':=(T*Val.hit (G:L) E (u j) (v j) (turns Z T G y j),
           (u j:L)*(turns Z T G y j).1,(v j:L)*(turns Z T G y j).1))
      (x':=(t*Val.hit (G:K) E (u j) (v j) (Val.walk z t G E p' q' x j),
           (u j:K)*(Val.walk z t G E p' q' x j).1,(v j:K)*(Val.walk z t G E p' q' x j).1))
      ⟨H.t₀.mul (H.hit _ _ hw),(P.red_int _).mul hw.1,(P.red_int _).mul hw.1⟩

#print axioms VRed.multiple
#print axioms Common.shift

end Place
end MAIS.CoinLine.Parity.Val
