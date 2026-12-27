import SixthBranchQuotients

/-! Replace the prefix by the formal variable P₁₁ before expanding.
This step removes the occurrence of α in the section and in both monic
quotients. The three reversed coefficients and the seven projected
remainders are then polynomial expressions on the unpunctured space. -/
namespace MF25.ReflectionSixthPacket.Source
open Polynomial MultiplicationBudget MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 30000
variable {R : Type} [CommRing R] [Algebra ℚ R]

def prefixT (Y : R[X]) (w : RowInput R) (P : R) :=
  let T := T3 Y w
  fixP Y (fixP Y (fixP Y T 3 P) 2 0) 1 ((vOf Y T).coeff 6*P)

theorem recovers_section (Y : R[X]) (w : RowInput R) :
    prefixT Y w (w.x*hOf Y (T3 Y w))=sectionT Y w := by
  dsimp only [prefixT,sectionT,T5,T4]
  rw [mul_assoc]

theorem prefix_top [Nontrivial R] (Y : R[X]) (w : RowInput R) (P : R) :
    Centered (prefixT Y w P) 12 := by
  have h₁ := fixP_center (Y:=Y) (T3_center Y w) (by decide : 3<4) P
  have h₂ := fixP_center (Y:=Y) h₁ (by decide : 2<4) 0
  exact fixP_center (Y:=Y) h₂ (by decide : 1<4) _

theorem prefix_h [Nontrivial R] {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) (P : R) :
    hOf Y (prefixT Y w P)=hOf Y (T3 Y w) := by
  have h₁ := fixP_center (Y:=Y) (T3_center Y w) (by decide : 3<4) P
  have h₂ := fixP_center (Y:=Y) h₁ (by decide : 2<4) 0
  exact (fixP_h hy h₂ (by decide : 1<4) _).trans
    ((fixP_h hy h₁ (by decide : 2<4) _).trans (fixP_h hy (T3_center Y w) (by decide : 3<4) _))

theorem section_h [Nontrivial R] {Y : R[X]} (hy : Centered Y 32) (w : RowInput R) :
    hOf Y (sectionT Y w)=hOf Y (T3 Y w) := by
  rw [←recovers_section,prefix_h hy]

theorem prescribed [Nontrivial R] {Y : R[X]} (hy : Centered Y 32) (w : RowInput R)
    {e P : R} (he : e*w.x=1) (h : hOf Y (T3 Y w)-e*P=0) :
    prefixT Y w P=sectionT Y w ∧
    (pOf Y (sectionT Y w)).coeff 11=P ∧ w.x*hOf Y (sectionT Y w)=P := by
  have e₁ : w.x*hOf Y (T3 Y w)=P := by
    rw [sub_eq_zero.mp h,←mul_assoc,mul_comm w.x e,he,one_mul]
  have e₂ : w.x*hOf Y (sectionT Y w)=P := by rw [section_h hy,e₁]
  refine ⟨?_,(sectionT_rows hy w).2.2.2.1.trans e₂,e₂⟩
  rw [←e₁,recovers_section]

structure Division (R : Type) [CommRing R] where
  Y : R[X]
  T : R[X]
  F : R
  G : R
  t : R
  c : R
  s : R
  r : R
  P : R

def input (Y T : R[X]) (w : RowInput R) (P : R) : Division R :=
  ⟨Y,T,w.f,w.g,w.t,w.c,w.s,w.r,P⟩

namespace Division
variable (d : Division R)
def V := vOf d.Y d.T
def W := wOf d.Y d.T
def L := lOf d.Y d.T
def D := dFactor d.T d.W d.t d.c d.s d.r
def Q := d.Y /ₘ d.D
def Remainder := d.Y %ₘ d.D
def A := d.V.coeff 6
def B := d.V.coeff 5
def k := d.W.coeff 2
def l := d.W.coeff 1
def J := d.L.coeff 3 - d.k*d.G-d.l*d.F
def N := d.V.coeff 4*d.P - (pOf d.Y d.T).coeff 7
def H := hOf d.Y d.T

def rev (e : R) (j : ℕ) :=
  let U := wbar d.V d.W
  e^3*(shiftR0 d.Q d.V).coeff j+e^2*(shiftR1 d.Q d.V U).coeff j+
    e*(shiftR2 d.Q d.V U).coeff j+(shiftR3 d.Q d.V U).coeff j

def projected (j : ℕ) :=
  d.Remainder.coeff j - d.Remainder.coeff 8*d.V.coeff j

def ninth := d.projected 9 - d.A*d.projected 11
def seventh := d.projected 7-d.A*d.ninth-d.B*d.projected 10-d.V.coeff 4*d.projected 11

def vector (e : R) : Fin 11 → R :=
  fun i =>
    match i.val with
    | 0 => d.J-e*d.N
    | 1 => d.H-e*d.P
    | 2 => d.F*d.rev e 5-d.G*d.rev e 6
    | 3 => d.F*(d.rev e 3-d.k*d.rev e 5-d.l*d.rev e 6)-(d.J-d.P)*d.rev e 6
    | 4 => d.projected 11
    | 5 => d.projected 10
    | 6 => d.ninth
    | 7 => d.seventh
    | 8 => d.projected 6
    | 9 => d.projected 5
    | _ => d.projected 3

def raw (e : R) :=
  d.H-e*d.P=0 ∧ d.J-e*d.N=0 ∧ d.F*d.rev e 5-d.G*d.rev e 6=0 ∧
  d.F*d.rev e 3-(d.L.coeff 3-d.P)*d.rev e 6=0 ∧
  d.projected 11=0 ∧ d.projected 10=0 ∧ d.projected 9=0 ∧ d.projected 7=0 ∧
  d.projected 6=0 ∧ d.projected 5=0 ∧ d.projected 3=0

omit [Algebra ℚ R] in
theorem vector_iff (e : R) : d.vector e=0 ↔ d.raw e := by
  have q (h : d.F*d.rev e 5-d.G*d.rev e 6=0) :
      d.F*(d.rev e 3-d.k*d.rev e 5-d.l*d.rev e 6)-(d.J-d.P)*d.rev e 6 =
        d.F*d.rev e 3-(d.L.coeff 3-d.P)*d.rev e 6 := by
    unfold J
    linear_combination -d.k*h
  constructor
  · intro a
    have f : d.F*d.rev e 5-d.G*d.rev e 6=0 := congrFun a 2
    have h₁ : d.projected 11=0 := congrFun a 4
    have h₂ : d.projected 10=0 := congrFun a 5
    have h₃ : d.ninth=0 := congrFun a 6
    have h₄ : d.seventh=0 := congrFun a 7
    refine ⟨congrFun a 1,congrFun a 0,f,?_,h₁,h₂,?_,?_,congrFun a 8,congrFun a 9,congrFun a 10⟩
    · rw [←q f]
      exact congrFun a 3
    · simpa only [ninth,h₁,mul_zero,sub_zero] using h₃
    · simpa only [seventh,h₁,h₂,h₃,mul_zero,sub_zero] using h₄
  · rintro ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩
    have hn : d.ninth=0 := by rw [ninth,h₄,h₆,mul_zero,sub_zero]
    have hs : d.seventh=0 := by rw [seventh,hn,h₄,h₅,h₇];ring
    funext i
    fin_cases i
    · exact h₁
    · exact h₀
    · exact h₂
    · exact (q h₂).trans h₃
    · exact h₄
    · exact h₅
    · exact hn
    · exact hs
    · exact h₈
    · exact h₉
    · exact h₁₀

end Division

variable {E : Type} [Field E] [CharZero E]

theorem projected_eq (Y : E[X]) (w : RowInput E) (P : E) (j : ℕ) (hj : 4<j ∨ j=3) :
    (input Y (sectionT Y w) w P).projected j=(secRsub Y (Constant.seed w)).coeff j := by
  have e : (wbar (secV Y w) (secW Y w)).coeff j=0 := by
    rcases hj with h|rfl
    · exact coeff_eq_zero_above (wbar_bound _ _) h
    · exact (wbar_top _ _).prev (by decide : 0<4)
  have c : secC Y (Constant.seed w)=secV Y w - (C w.x*wbar (secV Y w) (secW Y w)+C 0) := rfl
  rw [secRsub,coeff_sub,coeff_C_mul,c,map_zero,add_zero,coeff_sub _ _ j,coeff_C_mul,e,mul_zero,sub_zero]
  rfl

theorem tail_iff (Y : E[X]) (w : RowInput E) (P : E) :
    let d := input Y (sectionT Y w) w P
    (d.projected 11=0 ∧ d.projected 10=0 ∧ d.projected 9=0 ∧ d.projected 7=0 ∧
      d.projected 6=0 ∧ d.projected 5=0 ∧ d.projected 3=0) ↔
      ∀ j : Fin 11, 4 ≤ j.val → rows Y (Constant.seed w) j=0 := by
  dsimp only
  rw [projected_eq _ _ _ 11 (by decide),projected_eq _ _ _ 10 (by decide),
      projected_eq _ _ _ 9 (by decide),projected_eq _ _ _ 7 (by decide),
      projected_eq _ _ _ 6 (by decide),projected_eq _ _ _ 5 (by decide),
      projected_eq _ _ _ 3 (by decide)]
  constructor
  · rintro ⟨h₄,h₅,h₆,h₇,h₈,h₉,h₁₀⟩ j hj
    fin_cases j
    · exact False.elim (by exact (by decide : ¬ 4 ≤ (0:Fin 11).val) hj)
    · exact False.elim (by exact (by decide : ¬ 4 ≤ (1:Fin 11).val) hj)
    · exact False.elim (by exact (by decide : ¬ 4 ≤ (2:Fin 11).val) hj)
    · exact False.elim (by exact (by decide : ¬ 4 ≤ (3:Fin 11).val) hj)
    · exact h₄
    · exact h₅
    · exact h₆
    · exact h₇
    · exact h₈
    · exact h₉
    · exact h₁₀
  · intro h
    exact ⟨h 4 (by decide),h 5 (by decide),h 6 (by decide),h 7 (by decide),
      h 8 (by decide),h 9 (by decide),h 10 (by decide)⟩

theorem raw_iff (Y : E[X]) (w : RowInput E) (e P : E)
    (hh : w.x*hOf Y (sectionT Y w)=P) (hp : (pOf Y (sectionT Y w)).coeff 11=P) :
    (input Y (sectionT Y w) w P).raw e ↔ Constant.eleven Y w e P := by
  let d := input Y (sectionT Y w) w P
  have n : Constant.N Y w=d.N := by unfold Constant.N;rw [hp];rfl
  have a : Constant.slope3 Y w=d.L.coeff 3-d.P := by unfold Constant.slope3;rw [hh];rfl
  have r := tail_iff Y w P
  dsimp only at r
  rw [Division.raw,r,Constant.eleven,Constant.remaining,n,a]
  rfl

def equations (Y : R[X]) (w : RowInput R) (e P : R) :=
  (input Y (prefixT Y w P) w P).vector e

theorem equations_iff {Y : E[X]} (hy : Centered Y 32) (w : RowInput E)
    {e : E} (he : e*w.x=1) (P : E) :
    equations Y w e P=0 ↔ Constant.eleven Y w e P := by
  rw [equations,Division.vector_iff]
  by_cases h : hOf Y (T3 Y w)-e*P=0
  · obtain ⟨eq,hp,hh⟩ := prescribed hy w he h
    rw [eq,raw_iff _ _ _ _ hh hp]
  · constructor
    · intro r
      have a : hOf Y (prefixT Y w P)-e*P=0 := r.1
      rw [prefix_h hy] at a
      exact (h a).elim
    · intro r
      have a := r.1
      rw [section_h hy] at a
      exact (h a).elim

theorem affine_iff {Y : E[X]} (hy : Centered Y 32) (h Z : E) (a : Chart.Normal E)
    (hz : Z≠0) (he : a.e≠0) :
    Constant.normalizedEleven Y h Z a ↔
      equations Y (Constant.rowInput h Z a) (Z^2*a.e) (Chart.recover h Z a).P=0 :=
  (equations_iff hy _ (mul_inv_cancel₀ (mul_ne_zero (pow_ne_zero _ hz) he)) _).symm

#print axioms recovers_section
#print axioms prefix_h
#print axioms prescribed
#print axioms Division.vector_iff
#print axioms projected_eq
#print axioms tail_iff
#print axioms equations_iff
#print axioms affine_iff
end
end MF25.ReflectionSixthPacket.Source
