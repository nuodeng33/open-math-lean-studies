import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
namespace StructureCompetition.PrefixFamilies
open Set Topology
noncomputable section
def cub (A B C D x : ℝ) := A*x^3+B*x^2+C*x+D
def qua (a b c x : ℝ) := a*x^2+b*x+c
def pu (A B C a b c : ℝ) := A*(b^2-c*a)-B*b*a+C*a^2
def pv (A B D a b c : ℝ) := A*b*c-B*c*a+D*a^2
def res3x2 (A B C D a b c : ℝ) :=
  A^2*c^3-A*B*b*c^2-2*A*C*a*c^2+A*C*b^2*c+
  3*A*D*a*b*c-A*D*b^3+B^2*a*c^2-B*C*a*b*c-
  2*B*D*a^2*c+B*D*a*b^2+C^2*a^2*c-C*D*a^2*b+D^2*a^3
theorem pseudo_identity (A B C D a b c x : ℝ) :
    a^2*cub A B C D x = pu A B C a b c*x+pv A B D a b c+
      (a*A*x+a*B-A*b)*qua a b c x := by
  unfold cub qua pu pv
  ring
theorem res_identity (A B C D a b c : ℝ) :
    a^2*res3x2 A B C D a b c =
      a*(pv A B D a b c)^2-b*(pu A B C a b c)*(pv A B D a b c)+
        c*(pu A B C a b c)^2 := by
  unfold res3x2 pu pv
  ring
theorem res_definite_sign (A B C D a b c : ℝ) (h : 0 < 4*a*c-b^2) :
    0 ≤ a*res3x2 A B C D a b c := by
  let u := pu A B C a b c
  let v := pv A B D a b c
  have eq : 4*a*(a*v^2-b*u*v+c*u^2)=(2*a*v-b*u)^2+(4*a*c-b^2)*u^2 := by ring
  have pos := add_nonneg (sq_nonneg (2*a*v-b*u)) (mul_nonneg h.le (sq_nonneg u))
  have rr := res_identity A B C D a b c
  change a^2*res3x2 A B C D a b c=a*v^2-b*u*v+c*u^2 at rr
  rw [←rr] at eq
  have ha : a≠0 := by intro e;rw [e] at h;nlinarith [sq_nonneg b]
  have hp : 0 < a^2 := sq_pos_of_ne_zero ha
  have he : 4*a*(a^2*res3x2 A B C D a b c) =
      4*(a^2)*(a*res3x2 A B C D a b c) := by ring
  rw [he] at eq
  exact nonneg_of_mul_nonneg_right (eq.symm ▸ pos) (by positivity)
theorem res_real_zero (A B C D a b c : ℝ) (hA : A≠0)
    (hf : ∃ x, cub A B C D x=0) (hres : res3x2 A B C D a b c=0)
    (h : 4*a*c-b^2≤0) :
    ∃ x, cub A B C D x=0 ∧ qua a b c x=0 := by
  by_cases ha : a=0
  · subst a
    by_cases hb : b=0
    · subst b
      have hc : c=0 := by
        have he : A^2*c^3=0 := by simpa [res3x2] using hres
        by_contra hn
        exact (pow_ne_zero _ hn) ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hA))
      obtain ⟨x,hx⟩ := hf
      exact ⟨x,hx,by simp [qua,hc]⟩
    · let x := -c/b
      have hg : qua 0 b c x=0 := by unfold qua x;field_simp;ring
      have eq : res3x2 A B C D 0 b c = -A*b^3*cub A B C D x := by
        unfold res3x2 cub x
        field_simp
        ring
      rw [hres] at eq
      exact ⟨x,(mul_eq_zero.mp eq.symm).resolve_left (mul_ne_zero (neg_ne_zero.mpr hA) (pow_ne_zero _ hb)),hg⟩
  · let u := pu A B C a b c
    let v := pv A B D a b c
    have rr := res_identity A B C D a b c
    rw [hres,mul_zero] at rr
    change 0=a*v^2-b*u*v+c*u^2 at rr
    by_cases hu : u=0
    · have hv : v=0 := by
        rw [hu] at rr
        have he : a*v^2=0 := by nlinarith only [rr]
        by_contra hn
        exact (pow_ne_zero _ hn) ((mul_eq_zero.mp he).resolve_left ha)
      have hs : 0≤b^2-4*a*c := by linarith
      let s := Real.sqrt (b^2-4*a*c)
      have ss : s^2=b^2-4*a*c := Real.sq_sqrt hs
      let x := (-b+s)/(2*a)
      have hg : qua a b c x=0 := by
        unfold qua x
        field_simp
        nlinarith only [ss]
      have hf := pseudo_identity A B C D a b c x
      change a^2*cub A B C D x = u*x+v+(a*A*x+a*B-A*b)*qua a b c x at hf
      rw [hu,hv,hg] at hf
      simp only [zero_mul,mul_zero,add_zero] at hf
      exact ⟨x,(mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ ha),hg⟩
    · let x := -v/u
      have hg : qua a b c x=0 := by
        unfold qua x
        field_simp
        nlinarith only [rr]
      have hf := pseudo_identity A B C D a b c x
      change a^2*cub A B C D x = u*x+v+(a*A*x+a*B-A*b)*qua a b c x at hf
      have hx : u*x+v=0 := by unfold x;field_simp;ring
      rw [hx,hg,mul_zero,add_zero] at hf
      exact ⟨x,(mul_eq_zero.mp hf).resolve_left (pow_ne_zero _ ha),hg⟩
/-- Connected parameter interval, avoiding any continuous choice of a cubic root.
A complex-only common factor cannot change the real sign class. -/
theorem common_root_family (A B C D a b c : ℝ → ℝ)
    (hA : ∀ t,A t≠0)
    (hF : ∀ t,∃ x,cub (A t) (B t) (C t) (D t) x=0)
    (ca : Continuous a) (cb : Continuous b) (cc : Continuous c)
    (cr : Continuous (fun t=>res3x2 (A t) (B t) (C t) (D t) (a t) (b t) (c t)))
    (pos : ∃ t,0<a t ∧ 0<4*a t*c t-(b t)^2)
    (neg : ∃ t,a t<0 ∧ 0<4*a t*c t-(b t)^2) :
    ∃ t x,cub (A t) (B t) (C t) (D t) x=0 ∧ qua (a t) (b t) (c t) x=0 := by
  by_contra! no
  let R := fun t=>res3x2 (A t) (B t) (C t) (D t) (a t) (b t) (c t)
  let Q := fun t=>4*a t*c t-(b t)^2
  have cq : Continuous Q := by unfold Q;fun_prop
  let U : Set ℝ := {t | 0<R t ∨ (0<a t ∧ 0<Q t)}
  let V : Set ℝ := {t | R t<0 ∨ (a t<0 ∧ 0<Q t)}
  have cr' : Continuous R := cr
  have c0 : Continuous (fun _ : ℝ => (0:ℝ)) := continuous_const
  have ou : IsOpen U := by
    change IsOpen ({t : ℝ | 0 < R t} ∪ ({t : ℝ | 0 < a t} ∩ {t : ℝ | 0 < Q t}))
    exact (isOpen_lt c0 cr').union ((isOpen_lt c0 ca).inter (isOpen_lt c0 cq))
  have ov : IsOpen V := by
    change IsOpen ({t : ℝ | R t < 0} ∪ ({t : ℝ | a t < 0} ∩ {t : ℝ | 0 < Q t}))
    exact (isOpen_lt cr' c0).union ((isOpen_lt ca c0).inter (isOpen_lt c0 cq))
  have dis : Disjoint U V := by
    apply Set.disjoint_left.mpr
    intro t ht hs
    rcases ht with p|⟨p,q⟩ <;> rcases hs with r|⟨r,s⟩
    · exact (not_lt_of_ge p.le) r
    · have hh := res_definite_sign (A t) (B t) (C t) (D t) (a t) (b t) (c t) s
      exact (not_lt_of_ge hh) (mul_neg_of_neg_of_pos r p)
    · have hh := res_definite_sign (A t) (B t) (C t) (D t) (a t) (b t) (c t) q
      exact (not_lt_of_ge hh) (mul_neg_of_pos_of_neg p r)
    · exact (not_lt_of_ge p.le) r
  have cover : U ∪ V = univ := by
    apply Set.eq_univ_of_forall
    intro t
    rcases lt_trichotomy (R t) 0 with hr|hr|hr
    · exact Or.inr (Or.inl hr)
    · have hh : 0<Q t := by
        by_contra! bad
        obtain ⟨x,hx,hy⟩ := res_real_zero (A t) (B t) (C t) (D t) (a t) (b t) (c t)
          (hA t) (hF t) hr bad
        exact no t x hx hy
      have ne : a t≠0 := by intro e;change 0<4*a t*c t-(b t)^2 at hh;rw [e] at hh;nlinarith [sq_nonneg (b t)]
      rcases lt_or_gt_of_ne ne with hn|hp
      · exact Or.inr (Or.inr ⟨hn,hh⟩)
      · exact Or.inl (Or.inr ⟨hp,hh⟩)
    · exact Or.inl (Or.inl hr)
  have ec : Uᶜ=V := by
    ext t
    constructor
    · intro ht
      have h : t∈U∪V := by rw [cover];exact mem_univ t
      exact h.resolve_left ht
    · exact fun hV hU => Set.disjoint_left.mp dis hU hV
  have cl : IsClopen U := ⟨isOpen_compl_iff.mp (ec.symm ▸ ov),ou⟩
  obtain ⟨tp,hp,hq⟩ := pos
  obtain ⟨tn,hn,hq'⟩ := neg
  have pu : tp∈U := Or.inr ⟨hp,hq⟩
  have nv : tn∈V := Or.inr ⟨hn,hq'⟩
  rcases isClopen_iff.mp cl with e|e
  · rw [e] at pu;exact pu
  · apply Set.disjoint_left.mp dis (by rw [e];exact mem_univ tn) nv
#print axioms common_root_family
end
end StructureCompetition.PrefixFamilies
