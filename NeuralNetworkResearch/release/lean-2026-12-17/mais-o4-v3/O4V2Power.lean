import O4V2TraceAndCount
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Finsupp.Order
import Mathlib.Tactic

/-! The uniform pure-power normal-form theorem for the stationary system.
No assumption that roots are distinct or that the parameters are generic.
The only input is the strict total-degree decrease for each power rewrite.
-/

open scoped BigOperators Classical
open MvPolynomial
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι : Type} {a : ℕ}
abbrev Exps (ι : Type) := ι →₀ ℕ
abbrev Poly (ι : Type) := MvPolynomial ι ℝ

def head (a : ℕ) (i : ι) : Exps ι := Finsupp.single i a
def Small (a : ℕ) (v : Exps ι) := ∀ i, v i < a

variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)

theorem split {v : Exps ι} (h : ¬ Small a v) : ∃ i, head a i ≤ v := by
  simp only [Small,not_forall,not_lt] at h
  obtain ⟨i,hi⟩ := h
  exact ⟨i,Finsupp.single_le_iff.mpr hi⟩

def wt (x : Exps ι) := x.sum (fun _ n => n)

theorem wt_add (u v : Exps ι) : wt (u+v) = wt u + wt v :=
  Finsupp.sum_add_index' (h := fun _ ↦ id) (congrFun rfl) fun _ _ ↦ congrFun rfl

theorem wt_head (a : ℕ) (i : ι) : wt (head a i) = a :=
  Finsupp.sum_single_index (h := fun _ => id) rfl

include hd in
theorem smaller (i : ι) (u : Exps ι) (v : Exps ι) (hv : v ∈ (p i).support) :
    wt (u+v) < wt (u+head a i) := by
  rw [wt_add,wt_add,wt_head]
  exact Nat.add_lt_add_left (lt_of_le_of_lt (le_totalDegree hv) (hd i)) _

def nf (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a) (v : Exps ι) : Poly ι :=
  if h : Small a v then monomial v 1 else
    let i := (split h).choose
    let u := v - head a i
    ∑ w ∈ (p i).support.attach, (coeff w.val (p i)) • nf p hd (u + w.val)
termination_by wt v
decreasing_by
  have he : u + head a i = v := tsub_add_cancel_of_le (split h).choose_spec
  exact (smaller p hd i u w.val w.prop).trans_eq (congrArg wt he)

def step (i : ι) (u : Exps ι) : Poly ι :=
  ∑ w ∈ (p i).support, (coeff w (p i)) • nf p hd (u+w)

theorem chosen (v : Exps ι) (h : ¬ Small a v) :
    nf p hd v = step p hd (split h).choose (v - head a (split h).choose) := by
  rw [nf,dif_neg h,step]
  let i := (split h).choose
  exact Finset.sum_attach (p i).support (fun w => coeff w (p i) • nf p hd (v - head a i + w))

theorem step_pair (u : Exps ι) (i j : ι)
    (hi : ∀ w ∈ (p i).support, nf p hd (u+w+head a j) = step p hd j (u+w))
    (hj : ∀ w ∈ (p j).support, nf p hd (u+w+head a i) = step p hd i (u+w)) :
    step p hd i (u + head a j) = step p hd j (u + head a i) := by
  have aux (k l : ι)
      (h : ∀ w ∈ (p k).support, nf p hd (u+w+head a l) = step p hd l (u+w)) :
      step p hd k (u+head a l) =
        ∑ w ∈ (p k).support, coeff w (p k) • step p hd l (u+w) := by
    unfold step
    apply Finset.sum_congr rfl
    intro w hw
    rw [add_right_comm u (head a l) w,h _ hw]
    rfl
  rw [aux i j hi,aux j i hj]
  simp only [step,Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  apply Finset.sum_congr rfl
  intro v _
  rw [add_right_comm u v w,smul_comm]

theorem normal (u : Exps ι) (i : ι) :
    nf p hd (u+head a i) = step p hd i u := by
  suffices hh : ∀ v : Exps ι, ∀ j : ι, ∀ r, v = r + head a j → nf p hd v = step p hd j r from
    hh _ i u rfl
  intro v
  induction v using (measure (fun v : Exps ι => wt v)).wf.induction with
  | h v ih =>
    intro j r he
    have hn : ¬ Small a v := by
      intro ha
      have hh := ha j
      rw [he,Finsupp.add_apply,head,Finsupp.single_eq_same] at hh
      omega
    let k := (split hn).choose
    have hk : head a k ≤ v := (split hn).choose_spec
    rw [chosen p hd v hn]
    change step p hd k (v-head a k) = _
    by_cases hkj : k = j
    · rw [hkj,he,add_tsub_cancel_right]
    have hkr : head a k ≤ r := by
      rw [he] at hk
      rw [head,Finsupp.single_le_iff] at hk ⊢
      simpa [head,hkj,Ne.symm hkj] using hk
    let s := r - head a k
    have hr : s + head a k = r := tsub_add_cancel_of_le hkr
    have hv : v = s + head a j + head a k := by rw [add_right_comm,hr,he]
    have hw : v-head a k = s + head a j := by rw [hv,add_tsub_cancel_right]
    rw [hw,← hr]
    apply step_pair
    · intro w hw
      apply ih _ _ j (s+w) rfl
      change wt (s+w+head a j) < wt v
      rw [add_right_comm,hv]
      exact smaller p hd k _ w hw
    · intro w hw
      apply ih _ _ k (s+w) rfl
      change wt (s+w+head a k) < wt v
      rw [add_right_comm,hr,he]
      exact smaller p hd j _ w hw

#print axioms normal
end
end MAIS.O4.V2.Diamond

open scoped BigOperators Classical
open MvPolynomial Module
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι : Type} {a : ℕ}
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)

def reduction : Poly ι →ₗ[ℝ] Poly ι := (basisMonomials ι ℝ).constr ℝ (nf p hd)

theorem red_one (u : Exps ι) : reduction p hd (monomial u 1) = nf p hd u := by
  simpa [reduction,coe_basisMonomials] using (basisMonomials ι ℝ).constr_basis ℝ (nf p hd) u

theorem red_mon (u : Exps ι) (r : ℝ) :
    reduction p hd (monomial u r) = r • nf p hd u := by
  rw [← red_one,← map_smul,smul_monomial,smul_eq_mul,mul_one]

def equations (a : ℕ) (p : ι → Poly ι) (i : ι) : Poly ι := X i ^ a - p i
def relations (a : ℕ) (p : ι → Poly ι) := Ideal.span (Set.range (equations a p))

theorem reduce_generator (u : Exps ι) (i : ι) :
    reduction p hd (monomial u 1 * equations a p i) = 0 := by
  rw [equations,mul_sub,map_sub,sub_eq_zero,X_pow_eq_monomial,monomial_mul,mul_one,red_one]
  rw [show Finsupp.single i a = head a i by rfl,normal,step]
  conv_rhs => rw [(p i).as_sum,Finset.mul_sum,map_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [monomial_mul,one_mul,red_mon]

theorem reduce_multiple (r : Poly ι) (i : ι) :
    reduction p hd (r * equations a p i) = 0 := by
  rw [r.as_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro u _
  rw [show monomial u (coeff u r) = (coeff u r) • (monomial u (1:ℝ)) by
    rw [smul_monomial,smul_eq_mul,mul_one],smul_mul_assoc,map_smul,reduce_generator,smul_zero]

theorem kills {r : Poly ι} (hr : r ∈ relations a p) : reduction p hd r = 0 := by
  have h : ∀ w : Poly ι, reduction p hd (w*r) = 0 := by
    change r ∈ Submodule.span (Poly ι) (Set.range (equations a p)) at hr
    refine Submodule.span_induction (p := fun x _ => ∀ w : Poly ι, reduction p hd (w*x) = 0)
      ?_ ?_ ?_ ?_ hr
    · rintro _ ⟨i,rfl⟩ w
      exact reduce_multiple p hd w i
    · simp
    · intro x y _ _ hx hy w
      rw [mul_add,map_add,hx,hy,zero_add]
    · intro c x _ hx w
      rw [smul_eq_mul,← mul_assoc,hx]
  simpa using h 1

abbrev Box (ι : Type) (a : ℕ) := {u : Exps ι // Small a u}

def classes (a : ℕ) (p : ι → Poly ι) (u : Box ι a) : Poly ι ⧸ relations a p :=
  Ideal.Quotient.mk (relations a p) (monomial u.val 1)

include hd in
theorem independent : LinearIndependent ℝ (classes a p) := by
  let I := relations a p
  have h : I.restrictScalars ℝ ≤ LinearMap.ker (reduction p hd) := fun _ hx => kills p hd hx
  let f : (Poly ι ⧸ I) →ₗ[ℝ] Poly ι := (I.restrictScalars ℝ).liftQ (reduction p hd) h
  apply LinearIndependent.of_comp f
  have he : f ∘ classes a p = (basisMonomials ι ℝ) ∘ (Subtype.val : Box ι a → Exps ι) := by
    funext u
    change reduction p hd (monomial u.val 1) = (basisMonomials ι ℝ) u.val
    rw [red_one,nf,dif_pos u.prop,coe_basisMonomials]
  rw [he]
  exact (basisMonomials ι ℝ).linearIndependent.comp _ Subtype.val_injective

include hd in
theorem spanning (u : Exps ι) :
    Ideal.Quotient.mk (relations a p) (monomial u 1) ∈
      Submodule.span ℝ (Set.range (classes a p)) := by
  let I := relations a p
  let G := Submodule.span ℝ (Set.range (classes a p))
  let f := Ideal.Quotient.mkₐ ℝ I
  change f (monomial u 1) ∈ G
  induction u using (measure (fun v : Exps ι => wt v)).wf.induction with
  | h u ih =>
    by_cases hu : Small a u
    · exact Submodule.subset_span (Set.mem_range_self (f:=classes a p) ⟨u,hu⟩)
    obtain ⟨i,hi⟩ := split hu
    let s := u - head a i
    have he : s + head a i = u := tsub_add_cancel_of_le hi
    have hg : f (monomial (head a i) 1) = f (p i) := by
      rw [← sub_eq_zero,← map_sub]
      apply Ideal.Quotient.eq_zero_iff_mem.mpr
      have hh : equations a p i ∈ I := Ideal.subset_span (Set.mem_range_self (f:=equations a p) i)
      rw [equations,X_pow_eq_monomial] at hh
      exact hh
    rw [← he,show monomial (s+head a i) (1:ℝ) = monomial s 1 * monomial (head a i) 1 by
      rw [monomial_mul,mul_one],map_mul,hg,← map_mul,(p i).as_sum,Finset.mul_sum,map_sum]
    apply Submodule.sum_mem
    intro v hv
    rw [monomial_mul,one_mul,show monomial (s+v) (coeff v (p i)) =
        coeff v (p i) • (monomial (s+v) (1:ℝ)) by rw [smul_monomial,smul_eq_mul,mul_one],map_smul]
    apply G.smul_mem
    exact ih _ ((smaller p hd i s v hv).trans_eq (congrArg wt he))

def basis : Basis (Box ι a) ℝ (Poly ι ⧸ relations a p) :=
  Basis.mk (independent p hd) (by
    intro x _
    obtain ⟨r,rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mkₐ ℝ (relations a p) r ∈ _
    rw [r.as_sum,map_sum]
    apply Submodule.sum_mem
    intro v _
    rw [show monomial v (coeff v r) = coeff v r • (monomial v (1:ℝ)) by
      rw [smul_monomial,smul_eq_mul,mul_one],map_smul]
    exact Submodule.smul_mem _ _ (spanning p hd v))

def boxEquiv [Fintype ι] : Box ι a ≃ (ι → Fin a) where
  toFun v i := ⟨v.val i,v.prop i⟩
  invFun v := ⟨Finsupp.equivFunOnFinite.symm (fun i => (v i).val),by
    intro i; simpa using (v i).isLt⟩
  left_inv v := by ext i; simp
  right_inv v := by ext i; simp

#print axioms independent
#print axioms spanning
#print axioms basis
end
end MAIS.O4.V2.Diamond

/-! O4 v2 §5.2–3 connection: pure power equations with lower-degree RHS
    give a sign-pattern count on one common tuple, no separability assumption. -/
open scoped BigOperators Classical
open MvPolynomial Module SignType
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι J : Type} {a : ℕ}
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)

theorem system_iff (a : ℕ) (x : ι → ℝ) :
    (∀ g ∈ relations a p, aeval x g = 0) ↔ ∀ i, x i ^ a = aeval x (p i) := by
  constructor
  · intro h i
    have hh := h (equations a p i) (Ideal.subset_span (Set.mem_range_self (f:=equations a p) i))
    simpa [equations,sub_eq_zero] using hh
  · intro h
    have hi : relations a p ≤ RingHom.ker (aeval x : Poly ι →ₐ[ℝ] ℝ).toRingHom := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i,rfl⟩
      change aeval x (equations a p i) = 0
      simp [equations,h]
    exact fun g hg => hi hg

variable [Fintype ι]

def ord (ι : Type) [Fintype ι] (a : ℕ) : Box ι a ≃ Fin (a ^ Fintype.card ι) :=
  boxEquiv.trans (Fintype.equivFinOfCardEq (by simp))

def powerBasis : Basis (Fin (a ^ Fintype.card ι)) ℝ (Poly ι ⧸ relations a p) :=
  (basis p hd).reindex (ord ι a)

include hd in
theorem dimension : Module.finrank ℝ (Poly ι ⧸ relations a p) = a ^ Fintype.card ι := by
  rw [Module.finrank_eq_card_basis (powerBasis p hd),Fintype.card_fin]

variable [Fintype J] [DecidableEq J]

theorem joint (g : J → Poly ι) (ok : (J → SignType) → Prop) :
    (∃ x : ι → ℝ, (∀ i, x i ^ a = aeval x (p i)) ∧ ok (Trace.pattern g x)) ↔
    ∃ s, ok s ∧ 0 < Trace.count (powerBasis p hd) g s := by
  simp_rw [← system_iff p a]
  exact Trace.feasible (powerBasis p hd) g ok

#print axioms dimension
#print axioms joint
end
end MAIS.O4.V2.Diamond

/-! The formal matrix entries coincide with the sum of normal-form
  coefficients, not just a classically chosen diagonalization. -/
open scoped BigOperators Classical
open MvPolynomial Module
namespace MAIS.O4.V2.Diamond
noncomputable section
variable {ι : Type} {a : ℕ}
variable (p : ι → Poly ι) (hd : ∀ i, (p i).totalDegree < a)

def normalMap : (Poly ι ⧸ relations a p) →ₗ[ℝ] Poly ι :=
  ((relations a p).restrictScalars ℝ).liftQ (reduction p hd) (fun _ h => kills p hd h)

theorem coord_eq (r : Poly ι) (k : Box ι a) :
    (basis p hd).repr (Ideal.Quotient.mk (relations a p) r) k =
      coeff k.val (reduction p hd r) := by
  let f := (Finsupp.lapply k).comp (basis p hd).repr.toLinearMap
  let g := (lcoeff ℝ k.val).comp (normalMap p hd)
  have he : f = g := by
    apply (basis p hd).ext
    intro j
    change (basis p hd).repr (basis p hd j) k =
      coeff k.val (normalMap p hd (basis p hd j))
    rw [Basis.repr_self]
    rw [basis,Basis.mk_apply]
    change Finsupp.single j (1:ℝ) k = coeff k.val (reduction p hd (monomial j.val 1))
    rw [red_one,nf,dif_pos j.prop,coeff_monomial,Finsupp.single_apply]
    simp [Subtype.ext_iff,eq_comm]
  exact DFunLike.congr_fun he (Ideal.Quotient.mk (relations a p) r)

variable [Fintype ι]
abbrev Index (ι : Type) [Fintype ι] (a : ℕ) := Fin (a ^ Fintype.card ι)

def exponent (j : Index ι a) : Exps ι := ((ord ι a).symm j).val

theorem hermite_entry (g : Poly ι) (i j : Index ι a) :
    Trace.hermite (powerBasis p hd) (Ideal.Quotient.mk (relations a p) g) i j =
    ∑ k : Index ι a, coeff (exponent k) (reduction p hd (g *
      monomial (exponent i + exponent j + exponent k) 1)) := by
  apply Finset.sum_congr rfl
  intro k _
  have hb (v : Index ι a) : powerBasis p hd v =
      Ideal.Quotient.mk (relations a p) (monomial (exponent v) 1) := by
    rw [powerBasis,Basis.reindex_apply,basis,Basis.mk_apply]
    rfl
  rw [hb i,hb j,hb k,← map_mul,← map_mul,← map_mul,powerBasis,
    Basis.repr_reindex_apply,coord_eq, mul_assoc,mul_assoc g,← mul_assoc (monomial _ _),
    monomial_mul,monomial_mul,one_mul,one_mul]
  rfl

#print axioms coord_eq
#print axioms hermite_entry
end
end MAIS.O4.V2.Diamond
