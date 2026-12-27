import FirstPeakInteger
import SixthBranchConvolution

/-! Clear the rational coefficients of each polynomial once. For every
relevant power of X use the entire antidiagonal product and the balanced
integer merge. The conclusion holds in any nontrivial rational algebra. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.Fast
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
open MultiplicationBudget.BReflection.GeometricMass.Peak.Integer
noncomputable section
set_option maxHeartbeats 42000000
set_option maxRecDepth 85000

variable {K : Type} [CommRing K] (x : ℕ → K)

def scalar : IP → K
  | [] => 0
  | (m,c)::p => (c:K)*evalMKey x 43 0 m + scalar p

theorem scalar_rat [Algebra ℚ K] : ∀ p : IP, evalR 43 x (rat p)=scalar x p
  | [] => rfl
  | (m,c)::p => by rw [rat,scalar,evalR,scalar_rat p,map_intCast]

theorem scalar_append : ∀ p q : IP, scalar x (p++q)=scalar x p+scalar x q
  | [],q => by simp [scalar]
  | (m,c)::p,q => by rw [List.cons_append,scalar,scalar,scalar_append p q,add_assoc]

theorem scalar_aux : ∀ (n : ℕ) (p q : IP),
    scalar x (addAux n p q)=scalar x p+scalar x q
  | 0,p,q => scalar_append x p q
  | _+1,[],q => by simp [addAux,scalar]
  | _+1,(m,c)::p,[] => by simp [addAux,scalar]
  | n+1,(m,c)::p,(k,d)::q => by
    rw [addAux]
    split
    · simp only [scalar,scalar_aux n]
      ring
    · rename_i hm
      split
      · rw [scalar,scalar_aux n]
        simp only [scalar]
        ring
      · rename_i hk
        rw [Nat.blt_eq] at hm hk
        have e : m=k := by omega
        subst k
        split
        · rename_i hz
          rw [scalar_aux n,scalar,scalar]
          have he : (c:K)+(d:K)=0 := by rw [←Int.cast_add,hz,Int.cast_zero]
          rw [show (c:K) = -(d:K) from eq_neg_of_add_eq_zero_left he]
          ring
        · simp only [scalar,scalar_aux n,Int.cast_add]
          ring

theorem scalar_shift {m : ℕ} (hm : mkeyExpsLe 43 31 m=true) (c : ℤ) :
    ∀ p, safe p=true → scalar x (shift m c p)=(c:K)*evalMKey x 43 0 m*scalar x p
  | [],_ => by simp [shift,scalar]
  | (k,d)::p,h => by
    rw [safe,Bool.and_eq_true] at h
    rw [shift,scalar,scalar_shift hm c p h.2,scalar,Int.cast_mul,
      evalMKey_add_of_le _ (by decide : 31+31≤63) _ _ _ _ hm h.1]
    ring

theorem scalar_gather : ∀ t : List IP, scalar x (gather t).flatten=scalar x t.flatten
  | [] => rfl
  | [_] => rfl
  | p::q::t => by
    rw [gather,List.flatten_cons,scalar_append,plus,scalar_aux,scalar_gather t,List.flatten_cons,
      List.flatten_cons,scalar_append,scalar_append,add_assoc]

theorem scalar_collect : ∀ (n : ℕ) (t : List IP), scalar x (collect n t)=scalar x t.flatten
  | 0,_ => rfl
  | n+1,t => by rw [collect,scalar_collect n,scalar_gather]

theorem scalar_products : ∀ p q, safe p=true → safe q=true →
    scalar x (products p q).flatten=scalar x p*scalar x q
  | [],_,_,_ => by simp [products,scalar]
  | (m,c)::p,q,a,b => by
    rw [safe,Bool.and_eq_true] at a
    rw [products,List.flatten_cons,scalar_append,scalar_shift x a.1 c _ b,scalar_products p q a.2 b,
      scalar,add_mul]


def diagonal (q h : List IP) (i : ℕ) : ℕ → List (IP × IP)
  | 0 => []
  | j+1 => (q.getD j [], h.getD (i-j) []) :: diagonal q h i j

def times (q h : List IP) (i : ℕ) : IP :=
  collect 8 (blocks (diagonal q h i (i+1)))

def checked (m n : ℕ) (p q h : List IP) : Bool :=
  (List.range n).all (fun i => Nat.blt i m || decide (times q h i = p.getD i []))

def clears (d : ℚ) (p : ArrayP) (t : List IP) : Prop :=
  p.map (scaleRat d) = t.map rat

theorem guard {q : List IP} (hq : q.all safe=true) (i : ℕ) :
    safe (q.getD i [])=true := by
  by_cases hi : i<q.length
  · apply List.all_eq_true.mp hq
    rw [List.getD_eq_getElem _ _ hi]
    exact List.getElem_mem hi
  rw [List.getD_eq_default _ _ (by omega)]
  rfl

variable [Algebra ℚ K]

theorem scalar_get {d : ℚ} {p : ArrayP} {t : List IP}
    (h : clears d p t) (i : ℕ) :
    scalar x (t.getD i [])=algebraMap ℚ K d * (poly x p).coeff i := by
  rw [coeff,←value_scale,←scalar_rat]
  have u : rat (t.getD i [])=scaleRat d (p.getD i []) := by
    calc
      _ = (t.map rat).getD i (rat []) := (List.getD_map (l:=t) (d:=[]) rat).symm
      _ = (p.map (scaleRat d)).getD i (scaleRat d []) :=
        congrArg (fun u : ArrayP => u.getD i []) (Eq.symm (show p.map (scaleRat d) = t.map rat from h))
      _ = _ := List.getD_map (l:=p) (d:=[]) (scaleRat d)
  exact congrArg (value x) u

theorem scalar_diagonal {a b : ℚ} {q h : ArrayP} {s t : List IP}
    (hq : clears a q s) (hh : clears b h t)
    (hs : s.all safe=true) (ht : t.all safe=true) (i : ℕ) : ∀ j,
    scalar x (blocks (diagonal s t i j)).flatten = algebraMap ℚ K (a*b) *
      ∑ k ∈ Finset.range j, (poly x q).coeff k * (poly x h).coeff (i-k)
  | 0 => by rw [Finset.sum_range_zero,mul_zero];rfl
  | j+1 => by
    rw [diagonal,blocks,List.flatten_append,scalar_append,
      scalar_products x _ _ (guard hs _) (guard ht _),scalar_diagonal hq hh hs ht i j,
      scalar_get x hq,scalar_get x hh,Finset.sum_range_succ,map_mul]
    ring

theorem scalar_times {a b : ℚ} {q h : ArrayP} {s t : List IP}
    (hq : clears a q s) (hh : clears b h t)
    (hs : s.all safe=true) (ht : t.all safe=true) (i : ℕ) :
    scalar x (times s t i)=algebraMap ℚ K (a*b)*(poly x q*poly x h).coeff i := by
  rw [times,scalar_collect,scalar_diagonal x hq hh hs ht,
    coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

theorem high {a b : ℚ} {p q h : ArrayP} {r s t : List IP} {m : ℕ}
    (nz : a*b≠0) (hp : clears (a*b) p r) (hq : clears a q s) (hh : clears b h t)
    (hs : s.all safe=true) (ht : t.all safe=true)
    (e : checked m (max p.length (q.length+h.length)) r s t=true)
    (i : ℕ) (hi : m ≤ i) :
    (poly x p-poly x q*poly x h).coeff i=0 := by
  rw [coeff_sub]
  apply sub_eq_zero.mpr
  by_cases le : i<max p.length (q.length+h.length)
  · have H := List.all_eq_true.mp e i (List.mem_range.mpr le)
    have k : Nat.blt i m=false := by
      apply Bool.eq_false_iff.mpr
      intro w
      rw [Nat.blt_eq] at w
      omega
    simp only [k,Bool.false_or,decide_eq_true_eq] at H
    have v := scalar_times x hq hh hs ht i
    rw [H,scalar_get x hp] at v
    have l := congrArg (algebraMap ℚ K (a*b)⁻¹ * ·) v
    rw [←mul_assoc,←mul_assoc,←map_mul,inv_mul_cancel₀ nz,map_one,one_mul,one_mul] at l
    exact l
  · rw [coeff,List.getD_eq_default _ _ (show p.length ≤ i by omega),
      coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hz : value x []=0 := rfl
    rw [hz]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    have hji := Finset.mem_range.mp hj
    rw [coeff,coeff]
    by_cases u : q.length≤j
    · rw [List.getD_eq_default _ _ u,hz,zero_mul]
    · rw [List.getD_eq_default _ _ (show h.length ≤ i-j by omega),hz,mul_zero]

theorem quotient [Nontrivial K] {a b : ℚ} {p q h : ArrayP} {r s t : List IP} {m : ℕ}
    (hm : 0<m) (topQ : top q m) (nz : a*b≠0)
    (hp : clears (a*b) p r) (hq : clears a q s) (hh : clears b h t)
    (hs : s.all safe=true) (ht : t.all safe=true)
    (e : checked m (max p.length (q.length+h.length)) r s t=true) :
    poly x p /ₘ poly x q=poly x h ∧
    poly x p %ₘ poly x q=poly x p-poly x q*poly x h := by
  let R := poly x p-poly x q*poly x h
  have hc := centered x hm topQ
  have hr : R.natDegree≤m-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    exact fun i hi => high x nz hp hq hh hs ht e i (by omega)
  have hg : R.degree<(poly x q).degree := by
    rw [degree_eq_natDegree hc.monic.ne_zero,hc.degree]
    exact lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast (show R.natDegree < m by omega))
  exact div_modByMonic_unique (poly x h) R hc.monic ⟨sub_add_cancel _ _,hg⟩

#print axioms scalar_rat
#print axioms scalar_collect
#print axioms scalar_products
#print axioms scalar_get
#print axioms scalar_times
#print axioms high
#print axioms quotient
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Mid.Fast
