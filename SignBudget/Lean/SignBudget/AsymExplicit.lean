module

public import SignBudget.Asymmetric

@[expose] public section

/-!
# A whole-interval estimate for the asymmetric block

The block is due to Nima Sahraneshinsamani. Bounding its two signed
remainders separately avoids expansion of the degree-256 composition.
The resulting constant is below 5·10^19 on the whole gap interval.
-/

set_option autoImplicit false

open Set Polynomial
noncomputable section
namespace SignBudget.Asymmetric

def L (z : ℝ) := 2002*z^9+1287*z^8+792*z^7+462*z^6+252*z^5+126*z^4+
    56*z^3+21*z^2+6*z+1

def R (y : ℝ) := 2002*y^5+715*y^4+220*y^3+55*y^2+10*y+1

def C₆ : ℝ := 2347/32
def C₁₀ : ℝ := 5673/512
def C₆₀ : ℝ := 5*10^19

theorem L_bounds {z w : ℝ} (hz : z ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (2658:ℝ) 2670) :
    (L z-w*z^10)/32 ∈ Icc 0 C₆ := by
  obtain ⟨hl,hu⟩ := hz
  have hp (i j : ℕ) (h : i ≤ j) := pow_le_pow_of_le_one hl hu h
  have hm := mul_le_mul_of_nonneg_right hw.2 (pow_nonneg hl 10)
  have h' := mul_le_mul_of_nonneg_right hw.1 (pow_nonneg hl 10)
  constructor
  · unfold L
    have hn : 0 ≤ 792*z^7+462*z^6+252*z^5+126*z^4+56*z^3+21*z^2+6*z+1 := by
      positivity
    linarith only [hp 8 10 (by decide),hp 9 10 (by decide),hn,hm,pow_nonneg hl 10]
  · let Q := -2670*z^9-668*z^8+619*z^7+1411*z^6+1873*z^5+
        2125*z^4+2251*z^3+2307*z^2+2328*z+2334
    have hQ : 0 ≤ Q := by
      have hn : 0 ≤ 2125*z^4+2251*z^3+2307*z^2+2328*z+2334 := by positivity
      unfold Q
      linarith only [hp 5 7 (by decide),hp 6 7 (by decide),hp 7 8 (by decide),
        hp 7 9 (by decide),hn,pow_nonneg hl 7]
    have ha : 5005-L z-2670*(1-z^10) = (1-z)*Q := by unfold L Q;ring
    have hb := mul_nonneg (sub_nonneg.mpr hu) hQ
    unfold C₆
    linarith only [ha,hb,h',pow_le_one₀ (n:=10) hl hu]

theorem R_bounds {y w : ℝ} (hy : y ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (2658:ℝ) 2670) :
    (R y+w*y^6)/512 ∈ Icc 0 C₁₀ := by
  obtain ⟨hl,hu⟩ := hy
  have hw' : 0 ≤ w := by linarith [hw.1]
  have hp (j : ℕ) := pow_le_one₀ (n:=j) hl hu
  have hm := mul_le_mul hw.2 (hp 6) (pow_nonneg hl 6) (by norm_num)
  unfold R C₁₀
  constructor
  · positivity
  · linarith only [hu,hp 2,hp 3,hp 4,hp 5,hm]

def bounds (P : Poly) : Prop :=
  ∀ x ∈ Icc (-1:ℝ) 1, 1-P.eval x ∈ Icc 0 (C₁₀*(1-x)^10) ∧
    1+P.eval x ∈ Icc 0 (C₆*(1+x)^6)

private theorem interval_mul {s A b : ℝ} (hs : 0 ≤ s) (hb : b ∈ Icc 0 A) :
    b*s ∈ Icc 0 (A*s) := ⟨mul_nonneg hb.1 hs,mul_le_mul_of_nonneg_right hb.2 hs⟩

theorem explicit_block : ∃ P : Poly, Feasible 4 P ∧ bounds P := by
  obtain ⟨t,k,ht,hf,hk,hs⟩ := bounded_roots
  obtain ⟨Q,hQ,he⟩ := family_build hf hk hs
  let P := C (-1) + C (-4004/t) * (Q.comp input)
  have hp : Feasible 4 P := by
    obtain ⟨S,hS,hq⟩ := input_feasible.comp hQ
    exact ⟨S,hS,S.add_mem (hS.const_mem _) (scale _ hq)⟩
  have ht' : 0 < t := by linarith [ht.1]
  have hw : 2002/t ∈ Icc (2658:ℝ) 2670 :=
    ⟨(le_div_iff₀ ht').mpr (by linarith [ht.2]),(div_le_iff₀ ht').mpr (by linarith [ht.1])⟩
  refine ⟨P,hp,?_⟩
  intro x hx
  let y := 1/2+1/2*x
  let z := 1-y
  have hy : y ∈ Icc (0:ℝ) 1 := by
    unfold y; constructor <;> linarith [hx.1,hx.2]
  have hz : z ∈ Icc (0:ℝ) 1 := by
    unfold z; constructor <;> linarith [hy.1,hy.2]
  have hm : P.eval x = -1 + (-4004/t)*target t y := by
    simp only [P,input,y,eval_add,eval_mul,eval_C,eval_X,eval_comp,he]
  have he₁ : 1-P.eval x = ((R y+2002/t*y^6)/512)*(1-x)^10 := by
    rw [hm,show target t y = (y-1)^10*(y^6+t*rightFactor y)-t/2002 by
      linarith only [right_factor t y]]
    have heq : R y = 2002*rightFactor y := by unfold R rightFactor;ring
    rw [heq,show 1-x = -2*(y-1) by unfold y;ring]
    field_simp
    ring
  have he₂ : 1+P.eval x = ((L z-2002/t*z^10)/32)*(1+x)^6 := by
    have heq : L z = -2002*leftFactor y := by unfold z L leftFactor;ring
    rw [hm,heq,show 1+x = 2*y by unfold y;ring]
    unfold target z
    field_simp
    ring
  rw [he₁,he₂]
  exact ⟨interval_mul (by positivity) (R_bounds hy hw),
    interval_mul (by positivity) (L_bounds hz hw)⟩

private theorem raise_step {x y B C T : ℝ} {m n : ℕ}
    (h : y ∈ Icc 0 (B*x^m)) (hc : 0 ≤ C)
    (hs : C*B^n ≤ T) (hx : 0 ≤ x) :
    C*y^n ≤ T*x^(m*n) := by
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h.1 h.2 n) hc
  rw [mul_pow,←mul_assoc,←pow_mul] at hp
  exact hp.trans (mul_le_mul_of_nonneg_right hs (by positivity))

/-- A single eight-product circuit maps the full interval into itself
and has a uniform degree-sixty error estimate at both endpoints. -/
theorem explicit_mirror : ∃ P : Poly, Feasible 8 P ∧
    ∀ x ∈ Icc (-1:ℝ) 1,
      1-P.eval x ∈ Icc 0 (C₆₀*(1-x)^60) ∧
      1+P.eval x ∈ Icc 0 (C₆₀*(1+x)^60) := by
  obtain ⟨P,hP,h⟩ := explicit_block
  have hneg : Feasible 4 (-P) := by
    obtain ⟨S,hS,hp⟩ := hP
    exact ⟨S,hS,S.neg_mem hp⟩
  let Q := -(P.comp (-P))
  have hQ : Feasible 8 Q := by
    obtain ⟨S,hS,hp⟩ := hneg.comp hP
    exact ⟨S,hS,S.neg_mem hp⟩
  refine ⟨Q,hQ,?_⟩
  intro x hx
  obtain ⟨hp,hn⟩ := h x hx
  have hf : -P.eval x ∈ Icc (-1:ℝ) 1 := by constructor <;> linarith [hp.1,hn.1]
  obtain ⟨h₁,h₂⟩ := h _ hf
  rw [←sub_eq_add_neg] at h₂
  rw [sub_neg_eq_add] at h₁
  simp only [Q,eval_neg,eval_comp,sub_neg_eq_add,←sub_eq_add_neg]
  refine ⟨⟨h₂.1,h₂.2.trans ?_⟩,⟨h₁.1,h₁.2.trans ?_⟩⟩
  · exact raise_step (x:=1-x) (B:=C₁₀) (C:=C₆) (T:=C₆₀) (m:=10) (n:=6) hp (by norm_num [C₆])
      (by norm_num [C₆,C₁₀,C₆₀]) (by linarith [hx.2])
  · exact raise_step (x:=1+x) (B:=C₆) (C:=C₁₀) (T:=C₆₀) (m:=6) (n:=10) hn (by norm_num [C₁₀])
      (by norm_num [C₆,C₁₀,C₆₀]) (by linarith [hx.1])

theorem strong_moves : ∃ P : Poly, Feasible 8 P ∧ ∀ δ : ℝ, 0 ≤ δ →
    Moves P δ (1-C₆₀*(1-δ)^60) := by
  obtain ⟨P,hP,h⟩ := explicit_mirror
  refine ⟨P,hP,?_⟩
  intro δ hδ x hx
  have hx' : x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.1],hx.2⟩
  have hn : -x ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hx.2],by linarith [hx.1]⟩
  obtain ⟨ha,hb⟩ := (h _ hx').1
  obtain ⟨hc,hd⟩ := (h _ hn).2
  rw [←sub_eq_add_neg] at hd
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sub_nonneg.mpr hx.2)
    (sub_le_sub_left hx.1 1) 60) (show 0 ≤ C₆₀ by norm_num [C₆₀])
  constructor <;> constructor <;> linarith

theorem explicit_upper {δ : ℝ} (hδ : 0 ≤ δ) :
    E 8 δ ≤ C₆₀*(1-δ)^60 := by
  obtain ⟨P,hP,h⟩ := strong_moves
  have hs : 1-C₆₀*(1-δ)^60 ≤ 1 := sub_le_self _ (by unfold C₆₀;positivity)
  have he := E_le hP ((h δ hδ).fits hs)
  rwa [sub_sub_cancel] at he

def tailError (k : ℕ) (δ : ℝ) :=
  25/54 * (54/25*(1-δ))^(60^k)

theorem tail_step (k : ℕ) {δ : ℝ} (h₁ : δ ≤ 1) :
    C₆₀*(tailError k δ)^60 ≤ tailError (k+1) δ := by
  have hp := sub_nonneg.mpr h₁
  have hA : C₆₀*(25/54)^60 ≤ 25/54 := by norm_num [C₆₀]
  unfold tailError
  rw [mul_pow,←mul_assoc,pow_succ 60,pow_mul]
  exact mul_le_mul_of_nonneg_right hA (by positivity)

theorem tail_bounds (k : ℕ) {δ : ℝ} (h₁ : δ ≤ 1) (hs : 1-δ ≤ 25/54) :
    tailError k δ ∈ Icc (0:ℝ) 1 := by
  have hp := sub_nonneg.mpr h₁
  have hu : 54/25*(1-δ) ≤ 1 := by linarith
  have h := pow_le_one₀ (n:=60^k) (by positivity) hu
  unfold tailError
  exact ⟨by positivity,by linarith⟩

/-- The same rational constants work for all iteration counts. -/
theorem explicit_iterate (k : ℕ) {δ : ℝ} (h₁ : δ ≤ 1) (hs : 1-δ ≤ 25/54) :
    ∃ P : Poly, Feasible (8*k) P ∧ Moves P δ (1-tailError k δ) := by
  obtain ⟨Q,hQ,h⟩ := strong_moves
  induction k with
  | zero =>
    have he : 1-tailError 0 δ = δ := by norm_num [tailError];ring
    rw [he]
    refine ⟨X,⟨_,Built.start,Built.start.x_mem⟩,?_⟩
    intro x hx
    simpa using And.intro hx hx
  | succ k ih =>
    obtain ⟨P,hP,hm⟩ := ih
    have hpos := sub_nonneg.mpr (tail_bounds k h₁ hs).2
    have hf := hm.comp (h _ hpos)
    rw [sub_sub_cancel] at hf
    rw [Nat.mul_succ]
    refine ⟨_,hP.comp hQ,?_⟩
    intro x hx
    obtain ⟨⟨h₁',h₂'⟩,⟨h₃',h₄'⟩⟩ := hf x hx
    have he := sub_le_sub_left (tail_step k h₁) 1
    exact ⟨⟨he.trans h₁',h₂'⟩,⟨he.trans h₃',h₄'⟩⟩

theorem after {p : Poly} {m : ℕ} {δ σ : ℝ}
    (hp : Feasible m p) (hm : Moves p δ σ)
    (h₁ : σ ≤ 1) (hs : 1-σ ≤ 25/54) (k : ℕ) :
    E (m+8*k) δ ≤ tailError k σ := by
  obtain ⟨Q,hQ,h⟩ := explicit_iterate k h₁ hs
  have hu := sub_le_self (1:ℝ) (tail_bounds k h₁ hs).1
  have he := E_le (hp.comp hQ) ((hm.comp h).fits hu)
  rwa [sub_sub_cancel] at he

end SignBudget.Asymmetric
