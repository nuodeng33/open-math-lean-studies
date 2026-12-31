import SpinAlgebra

namespace KSSpin
variable {R : Type} [Ring R]

theorem product (x y : R) (n : ℕ) :
    (1+n • x) * (1+n • y) = 1+n • (x+y+n • (x*y)) := by
  rw [add_mul,one_mul,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,smul_add,smul_add]
  abel

theorem near_mul {n : ℕ} {x y : R} (hx : Near n x) (hy : Near n y) : Near n (x*y) := by
  obtain ⟨x,rfl⟩ := hx
  obtain ⟨y,rfl⟩ := hy
  exact ⟨_,product x y n⟩

theorem commutator (a b : R) (ha : (1+a)*(1-a)=1) (hb : (1+b)*(1-b)=1) :
    (1+a)*(1+b)*(1-a)*(1-b) = 1+(a*b-b*a)*((1-a)*(1-b)) := by
  have h : (1+a)*(1+b) = (1+b)*(1+a)+(a*b-b*a) := by noncomm_ring
  rw [h, add_mul, add_mul, mul_assoc (1+b), ha, mul_one, hb, mul_assoc]

def Approx (K : R → Prop) (n : ℕ) (a : R) : Prop :=
  ∃ U, Rev K U ∧ ∃ v : R, U=1+n • (a+2 • v)

namespace Source
variable (S : Source R)

theorem rminus {x : R} (h : S.G x) (k : ℕ) : Rev S.K (1-(2*k) • x) := by
  simpa only [smul_neg,sub_eq_add_neg] using S.rletter (S.hneg h) k

theorem scalar_comm (r : ℕ) :
    (2 • S.p)*((2*r) • S.d) - ((2*r) • S.d)*(2 • S.p) =
      (2*(2*r)) • (1+2 • -(S.d*S.p)) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_mul_assoc,mul_smul_comm,
      ← mul_smul,← mul_smul,mul_comm (2*r),← smul_sub]
  congr 1
  calc
    _ = (S.p*S.d+S.d*S.p)+2 • -(S.d*S.p) := by noncomm_ring
    _ = _ := by rw [S.flip]

theorem rtwo {x : R} (h : S.G x) : Rev S.K (1+2 • x) := by
  simpa only [mul_one] using S.rletter h 1

theorem scalar_word (r : ℕ) : Approx S.K (2*(2*r)) 1 := by
  have h₁ : Rev S.K (1-2 • S.p) := by simpa only [mul_one] using S.rminus S.hp 1
  have h₂ := S.rminus S.hd r
  refine ⟨_,S.rmul (S.rmul (S.rmul (S.rtwo S.hp) (S.rletter S.hd r)) h₁) h₂,?_⟩
  rw [commutator _ _ (S.undo S.hp 2) (S.undo S.hd (2*r)),S.scalar_comm,smul_mul_assoc]
  have hn : Near 2 (1-2 • S.p) := ⟨-S.p,by rw [smul_neg,sub_eq_add_neg]⟩
  have hm : Near 2 (1-(2*r) • S.d) :=
    ⟨-(r • S.d),by rw [smul_neg,← mul_smul,sub_eq_add_neg]⟩
  have hl : Near 2 (1+2 • -(S.d*S.p)) := ⟨_,rfl⟩
  obtain ⟨v,hv⟩ := near_mul hl (near_mul hn hm)
  exact ⟨v,by rw [hv]⟩

theorem scalar (j : ℕ) : Approx S.K (2*(2^j)) 1 := by
  cases j with
  | zero =>
    refine ⟨_,S.rsign,-1,?_⟩
    rw [pow_zero,mul_one]
    abel
  | succ j => rw [pow_succ']; exact S.scalar_word (2^j)

theorem add_words {a b : R} {m : ℕ} (ha : Approx S.K (2*m) a)
    (hb : Approx S.K (2*m) b) : Approx S.K (2*m) (a+b) := by
  obtain ⟨_,hu,u,rfl⟩ := ha
  obtain ⟨_,hv,v,rfl⟩ := hb
  refine ⟨_,S.rmul hu hv,u+v+m • ((a+2 • u)*(b+2 • v)),?_⟩
  rw [product]
  congr 2
  rw [mul_smul, smul_add, smul_add]
  abel

theorem symbol_word {x : R} (h : Symbol S.G x) (j : ℕ) : Approx S.K (2*(2^j)) x := by
  induction h with
  | scalar => exact S.scalar j
  | letter ha =>
    refine ⟨_,S.rletter ha (2^j),0,?_⟩
    rw [smul_zero,add_zero]
  | even x =>
    refine ⟨_,S.rone,-x,?_⟩
    rw [smul_neg,add_neg_cancel,smul_zero,add_zero]
  | add _ _ ih₁ ih₂ => exact S.add_words ih₁ ih₂

theorem raise_level {x z : R} {j : ℕ} (hx : x=1+(2*(2^j)) • z) (hz : Symbol S.G z) :
    ∃ U, Rev S.K U ∧ Near (2*(2^(j+1))) (x*U) := by
  obtain ⟨_,hu,v,rfl⟩ := S.symbol_word hz j
  refine ⟨_,hu,z+v+(2^j) • (z*(z+2 • v)),?_⟩
  rw [hx,product,pow_succ,← mul_assoc,mul_smul (2*(2^j)) 2]
  congr 2
  rw [mul_smul,smul_add,smul_add]
  abel

def Tangent : Prop :=
  ∀ j : ℕ, ∀ z : R, Word S.G (1+(2*(2^j)) • z) → Symbol S.G z

theorem clear_pow (h : S.Tangent) {x : R} (hw : Word S.G x) (hx : Near 2 x) (b : ℕ) :
    ∃ U, Rev S.K U ∧ Near (2*(2^b)) (x*U) := by
  induction b with
  | zero =>
    refine ⟨_,S.rone,?_⟩
    rwa [pow_zero,mul_one,mul_one]
  | succ j ih =>
    obtain ⟨U,hu,z,hz⟩ := ih
    have hword := Word.mul hw (S.positive (S.hsigned hu.1))
    rw [hz] at hword
    obtain ⟨W,hw',hn⟩ := S.raise_level hz (h j z hword)
    exact ⟨_,S.rmul hu hw',by rwa [← mul_assoc]⟩

end Source
end KSSpin
