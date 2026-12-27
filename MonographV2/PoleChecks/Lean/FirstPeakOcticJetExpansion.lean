import FirstPeakOcticJetEquation
import FirstPeakLayerInitial
import FirstPeakOcticJetHigh
import FirstPeakOcticJetLow
import FirstPeakOcticJetLast

/-! For odd and mixed rows the full fifth-order error has a further factor, the normalized odd parameter. The sign is read from the ordered input, including both displacements. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail
variable {K : Type} [Field K] [CharZero K]
def oddList : List ℕ := [2,4,10,12,13,15,17]
def oddTerms (t : Terms) := t.all fun m => m.1.any fun i => decide (i∈oddList)

theorem factor_value (v : ℕ → K) : factor.read v=v 19 := by
  have h : factor.read v=v 0^0*v (18+1) := value_atom v (by decide : 18<42) (by decide : 0<64)
  rw [h,pow_zero,one_mul]

theorem odd_letter (v : ℕ → K) (zero : v 19=0) {i : ℕ} (hi : i∈oddList) :
    (letter i).read v=0 := by
  simp only [oddList,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rw [letter,Expr.read_mul,factor_value,zero,zero_mul]

theorem odd_word (v : ℕ → K) (zero : v 19=0) :
    ∀ l : List ℕ, (l.any fun i => decide (i∈oddList))=true → (word l).read v=0
  | [],e => by contradiction
  | i::l,e => by
    rw [List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at e
    rw [word,Expr.read_mul]
    rcases e with z|z
    · rw [odd_letter v zero z,zero_mul]
    rw [odd_word v zero l z,mul_zero]

theorem odd_vanish (v : ℕ → K) (zero : v 19=0) :
    ∀ t : Terms, oddTerms t=true → (sumTerms t).read v=0
  | [],_ => rfl
  | (l,q)::t,e => by
    rw [oddTerms,List.all_cons,Bool.and_eq_true] at e
    rw [sumTerms,Expr.read_add,Expr.read_mul,odd_word v zero l e.1,zero_mul,
      odd_vanish v zero t e.2,zero_add]

theorem labels_zero (v : ℕ → K) (z : v 19=0) : Direction.labels (labels v) 0=labels v := by
  funext i
  rw [Direction.labels]
  split
  · rfl
  next p =>
    rw [zero_mul,labels]
    by_cases q : i.val<23
    · rw [Yst,ite_eq_left q,ite_eq_right p,Expr.read_mul,factor_value,z,zero_mul]
      all_goals omega
    rcases (show i.val=23 ∨ i.val=25 ∨ i.val=27 ∨ i.val=29 by omega) with l|l|l|l <;> rw [l]
    · exact (odd_letter v z (i:=17) (by decide)).symm
    · exact (odd_letter v z (i:=15) (by decide)).symm
    · change 0=(letter 13+num (7/8)*letter 11*letter 12).read v
      rw [Expr.read_add,odd_letter v z (i:=13) (by decide),Expr.read_mul,
        odd_letter v z (i:=12) (by decide),mul_zero,add_zero]
    · exact (odd_letter v z (i:=12) (by decide)).symm

theorem data_zero (v : ℕ → K) (z : v 19=0) : FiniteLayer.vary (data v) 0=data v := by
  have k (i : ℕ) (h : i∈oddList) := odd_letter v z h
  simp only [FiniteLayer.vary,data,Bst,Gst,Rst,Expr.read_add,Expr.read_mul,
    k 2 (by decide),k 4 (by decide),k 10 (by decide),k 12 (by decide),
    mul_zero,add_zero]

theorem exact_zero (v : ℕ → K) (z : v 19=0) (i : Fin 11) (hi : ¬FiniteLayer.evenSlot i) :
    exactRow v i=0 := by
  let r := rows (NormalB.target (labels v)) (data v)
  have e (j : Fin 11) (hj : ¬FiniteLayer.evenSlot j) : r j=0 := by
    have s := FiniteLayer.sign_action (labels v) (data v) 0 j
    rw [neg_zero,ite_eq_right hj,FiniteLayer.family,labels_zero v z,data_zero v z] at s
    unfold r
    linear_combination s/2
  have b : inputAt v 12=0 := odd_letter v z (by decide)
  change adjusted (inputAt v 11) (inputAt v 12) r i.val=0
  fin_cases i <;> first
    | exact False.elim (hi (by decide))
    | simp only [adjusted,e 0 (by decide),e 2 (by decide),e 3 (by decide),
        e 4 (by decide),e 6 (by decide),e 7 (by decide),e 9 (by decide),e 10 (by decide),
        b,zero_mul,mul_zero,add_zero,sub_zero]

#print axioms odd_letter
#print axioms odd_vanish
#print axioms labels_zero
#print axioms data_zero
#print axioms exact_zero
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Signed precision over an integral rational algebra. The auxiliary odd amplitude can be arbitrarily small relative to the common scale. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Tail Rates
variable {K A : Type} [Field K] [CharZero K] [CommRing A] [IsDomain A] [Algebra ℚ A]
    (φ : A →ₐ[ℚ] K) (inj : Function.Injective φ)
    {i : Fin 11} {main rest : Terms}

def parameterize (z : ℕ → A) (i : ℕ) : A[X] := if i=19 then X else C (z i)

theorem zero_error (v : ℕ → K) (h : v 19=0) (hi : ¬FiniteLayer.evenSlot i)
    (a : oddTerms main=true) (b : oddTerms rest=true) : error v i main rest=0 := by
  rw [error,exact_zero v h i hi,Expr.read_add,odd_vanish v h main a,
    odd_vanish v h rest b,add_zero,sub_zero]

include inj in
theorem precision_odd (x : ℕ → A) (hn : x 0≠0) (hi : ¬FiniteLayer.evenSlot i)
    (a : oddTerms main=true) (b : oddTerms rest=true)
    (hc : Expr.agrees 4 (eqn i.val) (sumTerms main+sumTerms rest)=true) :
    x 0^5*x 19 ∣ error x i main rest := by
  let y := parameterize x
  let F := error y i main rest
  obtain ⟨q,hq⟩ := precision y i hc
  change F=C (x 0)^5*q at hq
  have at_t (t : A) :
      F.eval t=error (fun j => if j=19 then t else x j) i main rest := by
    let e := rat (evalRingHom t)
    have h : e ∘ y=fun j => if j=19 then t else x j := by
      funext j
      change (parameterize x j).eval t=_
      by_cases r : j=19 <;> simp [parameterize,r]
    exact (change_ring e y i main rest).trans (congrArg (fun v => error v i main rest) h)
  have hzero : F.eval 0=0 := by
    apply inj
    rw [at_t,change_ring,map_zero]
    exact zero_error _ (by simp) hi a b
  rw [hq,eval_mul,eval_pow,eval_C] at hzero
  obtain ⟨c,hc'⟩ := (dvd_iff_isRoot (a:=0) (p:=q)).mpr
    ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 5 hn))
  rw [map_zero,sub_zero] at hc'
  have e := at_t (x 19)
  rw [hq,hc',eval_mul,eval_pow,eval_C,eval_mul,eval_X,
    show (fun j => if j=19 then x 19 else x j)=x by funext j;by_cases z : j=19 <;> simp [z]] at e
  exact ⟨c.eval (x 19),e.symm.trans (mul_assoc _ _ _).symm⟩

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {u b y w : Γ} {x : ℕ → A}

structure Normed (x : ℕ → A) (u b y w : Γ) : Prop where
  top : v (φ (x 0))=front u b y w
  ratio : v (φ (x 0))*v (φ (x 19))=odd b w
  letter_le : ∀ i, v (φ (inputAt x i))≤Weight.value u b y w (tag i)

include inj in
theorem error_lt (f : Frame u b y w) (z : Normed φ v x u b y w)
    (bd : ∀ a, v (φ a)≤1) (k : Kind)
    (extra : k≠.even → ¬FiniteLayer.evenSlot i ∧ oddTerms main=true ∧ oddTerms rest=true)
    (hc : Expr.agrees 4 (eqn i.val) (sumTerms main+sumTerms rest)=true) :
    v (φ (error x i main rest))<goal u b k := by
  by_cases e : k=Kind.even
  · obtain ⟨r,hr⟩ := precision x i hc
    rw [hr,map_mul,map_pow,map_mul,map_pow,z.top,e]
    exact (mul_le_of_le_one_right zero_le (bd r)).trans_lt f.even.2.2.2.2
  obtain ⟨a,p,q⟩ := extra e
  have hn : x 0≠0 := by
    intro h
    have l := z.top
    rw [h,map_zero,map_zero] at l
    exact lt_irrefl _ (f.up.trans_le ((le_max_left _ _).trans_eq l.symm))
  obtain ⟨r,hr⟩ := precision_odd φ inj x hn a p q hc
  rw [hr,map_mul φ,map_mul φ,map_pow φ,map_mul v,map_mul v,map_pow v,
    show v (φ (x 0))^5=v (φ (x 0))^4*v (φ (x 0)) from pow_succ _ 4,
    mul_assoc _ (v (φ (x 0))) _,z.ratio,z.top]
  refine (mul_le_of_le_one_right zero_le (bd r)).trans_lt ?_
  cases k
  · contradiction
  · exact f.odd_rows.2.2.2
  exact f.mixed.2.2.2.2

#print axioms zero_error
#print axioms precision_odd
#print axioms error_lt
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Strict estimates for all eleven corrected rows. There is no solution hypothesis, so the same result applies to interpolation at either value of a free coordinate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

open Rates
open FiniteLayer (expr_map)
variable {K A : Type} [Field K] [CharZero K] [CommRing A] [IsDomain A] [Algebra ℚ A]
    (φ : A →ₐ[ℚ] K) (inj : Function.Injective φ)
    {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)
    {u b y w : Γ} {x : ℕ → A}

def gap (z : ℕ → K) (i : Fin 11) (terms : Terms) (size : Γ) : Prop :=
  v (exactRow z i-(sumTerms terms).read z)<size

structure Expansion (z : ℕ → K) (u b : Γ) : Prop where
  e0 : gap v z 0 head0 (u*b)
  e1 : gap v z 1 head1 u
  e2 : gap v z 2 head2 b
  e3 : gap v z 3 head3 (u*b)
  e4 : gap v z 4 head4 (u*b)
  e5 : gap v z 5 head5 u
  e6 : gap v z 6 head6 b
  e7 : gap v z 7 head7 (u*b)
  e8 : gap v z 8 head8 u
  e9 : gap v z 9 head9 b
  e10 : gap v z 10 head10 (u*b)

include inj
theorem single (f : Frame u b y w) (z : Normed φ v x u b y w) (bd : ∀ a, v (φ a)≤1)
    (i : Fin 11) (main rest : Terms) (k : Kind)
    (extra : k≠.even → ¬FiniteLayer.evenSlot i ∧ oddTerms main=true ∧ oddTerms rest=true)
    (hc : Expr.agrees 4 (eqn i.val) (sumTerms main+sumTerms rest)=true)
    (hr : strict k rest=true) :
    gap v (φ ∘ x) i main (goal u b k) := by
  have e := error_lt φ inj v f z bd k extra hc
  have q := small_terms x φ.toRingHom v f bd z.letter_le k rest hr
  change v (φ ((sumTerms rest).read x))<_ at q
  have s := v.map_add_lt e q
  rw [error,Expr.read_add,map_sub φ,map_add φ,←sub_sub,sub_add_cancel,natural,expr_map φ] at s
  exact s

theorem expansion (f : Frame u b y w) (z : Normed φ v x u b y w)
    (bd : ∀ a, v (φ a)≤1) : Expansion v (φ ∘ x) u b := by
  constructor
  · exact single φ inj v f z bd 0 head0 tail0 .mixed
      (fun _ => by decide +kernel) shape0 small0
  · exact single φ inj v f z bd 1 head1 tail1 .even
      (fun e => False.elim (e rfl)) shape1 small1
  · exact single φ inj v f z bd 2 head2 tail2 .odd
      (fun _ => by decide +kernel) shape2 small2
  · exact single φ inj v f z bd 3 head3 tail3 .mixed
      (fun _ => by decide +kernel) shape3 small3
  · exact single φ inj v f z bd 4 head4 tail4 .mixed
      (fun _ => by decide +kernel) shape4 small4
  · exact single φ inj v f z bd 5 head5 tail5 .even
      (fun e => False.elim (e rfl)) shape5 small5
  · exact single φ inj v f z bd 6 head6 tail6 .odd
      (fun _ => by decide +kernel) shape6 small6
  · exact single φ inj v f z bd 7 head7 tail7 .mixed
      (fun _ => by decide +kernel) shape7 small7
  · exact single φ inj v f z bd 8 head8 tail8 .even
      (fun e => False.elim (e rfl)) shape8 small8
  · exact single φ inj v f z bd 9 head9 tail9 .odd
      (fun _ => by decide +kernel) shape9 small9
  · exact single φ inj v f z bd 10 head10 tail10 .mixed
      (fun _ => by decide +kernel) shape10 small10

#print axioms single
#print axioms expansion
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
