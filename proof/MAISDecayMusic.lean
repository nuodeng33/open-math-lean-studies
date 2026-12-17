module

public import MAISDecayProjection

@[expose] public section

/-! Strict-support bridge with no enumeration of other irreducibles.
An exact pairing formula gives both a strict >1/20 gap and zero off
support, even for a class and its distinct complex conjugate. -/
namespace MAIS.CosetSelection
open MAIS.Decay
noncomputable section
open scoped Classical

def sgn (a : S5) : ℝ := ((Equiv.Perm.sign a : ℤ) : ℝ)

theorem sgn_ok : IsSign sgn where
  sign := by
    intro a
    unfold sgn
    rcases Int.units_eq_one_or (Equiv.Perm.sign a) with h|h <;> simp [h]
  mul := by intro a b; simp [sgn]
  neg := ⟨Equiv.swap 0 1,by simp [sgn,Equiv.Perm.sign_swap (by decide : (0:Fin 5) ≠ 1)]⟩

def signs := signC sgn

theorem degree_data : standard 1 = 4 ∧ pairResidual 1 = 5 ∧ signs 1 = 1 := by
  have h (X : Type) [Fintype X] [DecidableEq X] [MulAction S5 X] :
      fixedX X 1 = Fintype.card X := by simp [fixedX]
  simp only [standard,pairResidual,pointChar,pairChar,Pi.sub_apply,permFD_char,h,
    orbit_certificates.1,signs,signC,sgn_ok.one_val]
  norm_num

theorem distinct :
    standard ≠ 1 ∧ signs ≠ 1 ∧ pairResidual ≠ 1 ∧ standard ≠ signs ∧
    standard ≠ pairResidual ∧ signs ≠ pairResidual := by
  obtain ⟨a,ha⟩ := sgn_ok.neg
  have hs : signs ≠ 1 := by
    intro he
    have hz := congrFun he a
    norm_num [signs,signC,ha] at hz
  obtain ⟨h₁,h₂,h₃⟩ := degree_data
  refine ⟨?_,hs,?_,?_,?_,?_⟩ <;> intro h <;>
    have he := congrFun h 1 <;> norm_num [h₁,h₂,h₃] at he

def specified (c : S5 → ℂ) : Prop := c = standard ∨ c = signs ∨ c = pairResidual

theorem specified_valid {c : S5 → ℂ} (h : specified c) :
    c ∈ irreducibles S5 ∧ c ≠ 1 ∧ star c = c := by
  obtain ⟨hp,hq⟩ := residual_irreducible
  obtain ⟨hp',hs',hq',_⟩ := distinct
  rcases h with rfl|rfl|rfl
  · refine ⟨hp,hp',?_⟩
    funext s
    simp [standard,point_apply]
  · refine ⟨sgn_ok.simple,hs',?_⟩
    funext s
    simp [signs,signC]
  · refine ⟨hq,hq',?_⟩
    funext s
    simp [pairResidual,pair_apply,point_apply]

def parts (S : Set (S5 → ℂ)) : Set (Finset (S5 → ℂ)) :=
  (fun c => {c}) '' S

theorem beta_conjugate {ι : Type*} [Fintype ι] (x : Weights ι S5) (χ : S5 → ℂ) :
    characterBeta x (star χ) = star (characterBeta x χ) := by
  simp only [characterBeta,star_div₀,star_sum,star_mul,Pi.star_apply,
    Complex.star_def,Complex.conj_ofReal,star_pow,star_natCast]
  simp [mul_comm]

theorem strict_by_pairing {ι : Type*} [Fintype ι] {x : Weights ι S5} {f : S5 → ℝ}
    (hx : realizes x f) (h0 : 0 < f 1) {M : ℝ} (hM : ∀ s, |f s| < M)
    {S : Set (S5 → ℂ)} (hs : ∀ c ∈ S, specified c)
    (hin : ∀ c ∈ S, M ≤ 20 * ‖pairing f c‖)
    (hout : ∀ c ∈ irreducibles S5, c ∉ S → pairing f c = 0)
    {ε : ℝ} (hε : 0 < ε) (he : ε ≤ 1/20) :
    StrictSupport ε (parts S) x := by
  have h₁ : (1:S5 → ℂ) ∉ S := fun h => (specified_valid (hs 1 h)).2.1 rfl
  have hm := pairing_mean_zero (hout 1 trivial_char h₁)
  obtain ⟨hn,hb⟩ := hx.tensor_bounds hm h0 hM
  refine ⟨hn,?_,?_,?_⟩
  · rintro _ ⟨c,hc,rfl⟩
    obtain ⟨hi,ht,hc'⟩ := specified_valid (hs c hc)
    exact ⟨c,⟨hi,ht⟩,by simp [conjugateClass,hc']⟩
  · rintro _ ⟨c,hc,rfl⟩
    have hi := (specified_valid (hs c hc)).1
    simp only [classWeight,Finset.sum_singleton,hx.project hm hi,
      norm_div,norm_star,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hn]
    apply he.trans_lt
    rw [Real.sqrt_sq (by positivity),lt_div_iff₀ hn]
    linarith only [hb,hin c hc]
  · rintro _ ⟨c,⟨hi,_⟩,rfl⟩ ho
    have hc : c ∉ S := by
      intro h
      have h' := (specified_valid (hs c h)).2.2
      exact ho ⟨c,h,by simp [conjugateClass,h']⟩
    have hz : characterBeta x c = 0 := by rw [hx.project hm hi,hout _ hi hc,star_zero,zero_div]
    have hzero : classWeight x (conjugateClass c) = 0 := by
      unfold classWeight
      rw [Finset.sum_eq_zero]
      · exact Real.sqrt_zero
      intro t ht
      simp only [conjugateClass,Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl|rfl <;> simp [beta_conjugate,hz]
    exact hzero.trans_lt hε

#print axioms specified_valid
#print axioms strict_by_pairing
end
end MAIS.CosetSelection
