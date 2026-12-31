import SpinLift
import Mathlib.Tactic.Ring

namespace KSSpin
variable {R : Type} [Ring R]

theorem choose (b d : ℕ) : ∃ u v : ℕ, (2*(2^b))*u=(2*d+1)*v+1 := by
  induction b with
  | zero => exact ⟨d+1,1,by ring⟩
  | succ b ih =>
    obtain ⟨u,v,h⟩ := ih
    refine ⟨u*(d+1),v*(2*(d+1))+1,?_⟩
    calc
      _ = ((2*(2^b))*u)*(2*(d+1)) := by ring
      _ = _ := by rw [h]; ring

theorem merge {n m u v : ℕ} (h : n*u=m*v+1) {x : R} (hn : Near n x) (hm : Near m x) :
    Near (n*m) x := by
  obtain ⟨a,ha⟩ := hn
  obtain ⟨b,hb⟩ := hm
  have hh : n • a=m • b := add_left_cancel (ha.symm.trans hb)
  refine ⟨u • b-v • a,?_⟩
  have h₁ : (n*m) • (u • b) = (n*u) • (m • b) := by
    rw [← mul_smul,← mul_smul]; congr 1; ring
  have h₂ : (n*m) • (v • a) = (m*v) • (n • a) := by
    rw [← mul_smul,← mul_smul]; congr 1; ring
  rw [smul_sub,h₁,h₂,h,hh,add_smul,one_smul,hb]
  abel

theorem cancel_pair {m : ℕ} {x y u v : R} (hx : Near m (x*u)) (hy : Near m (y*v)) :
    Near m ((x*y)*(v*u)) := by
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  refine ⟨a+x*b*u,?_⟩
  calc
    _ = (x*(y*v))*u := by simp only [mul_assoc]
    _ = _ := by rw [hb,mul_add,mul_one,add_mul,ha,mul_smul_comm,smul_mul_assoc,smul_add,add_assoc]

namespace Source
variable (S : Source R)

theorem one_cancel {x : R} (hx : S.G x) {m c v : ℕ} (h : c=m*v+1) :
    Near m ((1+x)*(1+c • (-x))) := by
  refine ⟨v • (-x),?_⟩
  rw [add_mul,one_mul,mul_add,mul_one,mul_smul_comm,mul_neg,S.hnil hx,
      neg_zero,smul_zero,add_zero,h,add_smul,one_smul,mul_smul]
  abel

theorem cancel_word {x : R} (hw : Word S.G x) {n m u v : ℕ} (h : (2*n)*u=m*v+1) :
    ∃ U, Rev S.K U ∧ Near (2*n) U ∧ Near m (x*U) := by
  induction hw with
  | one =>
    refine ⟨_,S.rone,⟨0,?_⟩,⟨0,?_⟩⟩ <;> simp
  | @single a ha =>
    have hr : Rev S.K (1+((2*n)*u) • (-a)) := by
      rw [mul_assoc]
      exact S.rletter (S.hneg ha) (n*u)
    exact ⟨_,hr,⟨u • (-a),by rw [mul_smul]⟩,S.one_cancel ha h⟩
  | mul _ _ ih₁ ih₂ =>
    obtain ⟨_,ra,aa,ba⟩ := ih₁
    obtain ⟨_,rb,ab,bb⟩ := ih₂
    exact ⟨_,S.rmul rb ra,near_mul ab aa,cancel_pair ba bb⟩

def Congruence : Prop :=
  ∃ b d : ℕ, ∀ x : R, Word S.G x → Near ((2*(2^b))*(2*d+1)) x → S.K x

theorem level_two (ht : S.Tangent) (hc : S.Congruence) {x : R}
    (hw : Word S.G x ∨ Word S.G (-x)) (hx : Near 2 x) : S.K x := by
  obtain ⟨b,d,h⟩ := hc
  have hw' := S.positive hw
  obtain ⟨U,ru,hu⟩ := S.clear_pow ht hw' hx b
  have hxu := Word.mul hw' (S.positive (S.hsigned ru.1))
  obtain ⟨_,_,hts⟩ := choose b d
  obtain ⟨W,rw',hn,hm⟩ := S.cancel_word hxu hts
  exact S.recover ru (S.recover rw' (h _ (Word.mul hxu (S.positive (S.hsigned rw'.1)))
      (merge hts (near_mul hu hn) hm)))

end Source
end KSSpin
