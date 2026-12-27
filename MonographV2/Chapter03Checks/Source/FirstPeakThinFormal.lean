import FirstPeakThinTurns
import FirstPeakThinMatchesLow
import FirstPeakLayerPull
import FirstPeakThinMap
import FirstPeakPoleLayerSymmetric
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Exact evaluations of all eleven rows through the common order, before specializing the formal odd direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 104000
open Polynomial OrderedB BRowBridge Source
variable {R : Type} [CommRing R] [Algebra ℚ R] (v : ℕ → R) [Nontrivial R]
    (hv : v 0^(8+1)=0)
include hv

theorem read_level (i : ℕ) (hi : i=3 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=9 ∨ i=10 ∨ i=11) :
    (level i).read v=Tenth.Rescaled.level (point v) (z.read v) i := by
  let d := point v
  let A := Wide.lower d.T d.V d.W d.L (pOf d.Y d.T) (d.Y%ₘd.T) (z.read v) 1 d.s d.r
  have h8 : slot8.read v=A.coeff 8 :=
    (Expr.eq_of_agrees v hv correct8).symm.trans (read_lower v hv 8 (by decide))
  have step {j : ℕ} {e : Expr} (eq : e.read v=A.coeff j) (hk : level j=e-slot8*slot V j) :
      (level j).read v=Tenth.Rescaled.level (point v) (z.read v) j := by
    rw [hk,Expr.read_sub,Expr.read_mul,h8,slot_read,colV v hv,eq]
    rfl
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact step ((Expr.eq_of_agrees v hv correct3).symm.trans (read_lower v hv 3 (by decide))) rfl
  · exact step ((Expr.eq_of_agrees v hv correct5).symm.trans (read_lower v hv 5 (by decide))) rfl
  · exact step ((Expr.eq_of_agrees v hv correct6).symm.trans (read_lower v hv 6 (by decide))) rfl
  · exact step ((Expr.eq_of_agrees v hv correct7).symm.trans (read_lower v hv 7 (by decide))) rfl
  · exact step ((Expr.eq_of_agrees v hv correct9).symm.trans (read_lower v hv 9 (by decide))) rfl
  · exact step ((Expr.eq_of_agrees v hv correct10).symm.trans (read_lower v hv 10 (by decide))) rfl
  exact step ((Expr.eq_of_agrees v hv correct11).symm.trans (read_lower v hv 11 (by decide))) rfl

theorem read_nine : nine.read v=Tenth.Rescaled.nine (point v) (z.read v) := by
  rw [nine,Expr.read_sub,Expr.read_mul,read_level v hv 9 (by decide),read_level v hv 11 (by decide),
    slot_read,colV v hv]
  rfl

theorem read_seven : seven.read v=Tenth.Rescaled.seven (point v) (z.read v) := by
  simp only [seven,Expr.read_sub,Expr.read_mul,read_nine v hv,slot_read,colV v hv,
    read_level v hv 7 (by decide),read_level v hv 10 (by decide),read_level v hv 11 (by decide)]
  rfl

theorem read_clear (c : Expr) (i : ℕ) (hi : i=3 ∨ i=5 ∨ i=6) :
    (clean c i).read v=Thin.clear (point v) (z.read v) (q.read v) (c.read v) i := by
  have eq := read_level v hv i (by omega)
  simp only [clean,Expr.read_sub,Expr.read_add,Expr.read_mul,eq,read_level v hv 10 (by decide),
    read_nine v hv,slot_read,colV v hv,colP v hv,colL v hv,read_if,zero_read,num_read,map_ofNat]
  rfl

theorem read_six : six.read v=Thin.six (point v) (z.read v) (q.read v) := by
  rw [six,read_clear v hv _ 6 (by decide)]
  simp only [Expr.read_sub,Expr.read_mul,slot_read,colV v hv,colW v hv,num_read,map_ofNat]
  rfl

theorem read_five : five.read v=Thin.five (point v) (z.read v) (q.read v) := by
  rw [five,read_clear v hv _ 5 (by decide)]
  simp only [Expr.read_sub,Expr.read_mul,slot_read,colV v hv,colW v hv,num_read,map_ofNat]
  rfl

theorem read_three : three.read v=Thin.three (point v) (z.read v) (q.read v) := by
  simp only [three,Expr.read_sub,Expr.read_mul,read_five v hv,read_six v hv,slot_read,
    colW v hv,read_clear v hv _ 3 (by decide)]
  simp only [Expr.read_add,Expr.read_sub,Expr.read_mul,slot_read,colV v hv,colW v hv,num_read,map_ofNat]
  rfl

theorem read_H : H.read v=(point v).H := by
  simp only [H,Expr.read_add,Expr.read_sub,Expr.read_mul,slot_read,colV v hv,colW v hv,num_read,map_ofNat]
  rfl

theorem read_J : J.read v=(point v).J := by
  simp only [J,Expr.read_sub,Expr.read_mul,colL v hv,slot_read,colW v hv,one,num_read,map_one]
  rfl

theorem read_N : N.read v=(point v).N := by
  simp only [N,Expr.read_sub,Expr.read_mul,colP v hv,slot_read,colV v hv]
  rfl

theorem program_eq (i : Fin 11) : (program.getD i.val nul).read v=
    Thin.system (point v) (z.read v) (q.read v) (t.read v) (e.read v) i := by
  fin_cases i
  · exact read_H v hv
  · change (J+num (1/2)*p).read v=(point v).J+algebraMap ℚ R (1/2)*(point v).P
    rw [Expr.read_add,Expr.read_mul,read_J v hv,num_read];rfl
  · exact read_N v hv
  · change (z*level 10+num 2*q*x).read v=_
    rw [Expr.read_add,Expr.read_mul,Expr.read_mul,Expr.read_mul,num_read,map_ofNat,
      read_level v hv 10 (by decide)]
    rfl
  · change (nine-t*level 10).read v=_
    rw [Expr.read_sub,Expr.read_mul,read_nine v hv,read_level v hv 10 (by decide)]
    rfl
  · change (level 11-q*p).read v=_
    rw [Expr.read_sub,Expr.read_mul,read_level v hv 11 (by decide)]
    rfl
  · change (seven+q*N).read v=_
    rw [Expr.read_add,Expr.read_mul,read_seven v hv,read_N v hv]
    rfl
  · exact read_six v hv
  · exact read_five v hv
  · exact read_three v hv
  exact read_extra v hv

def windows : Fin 11 → RP :=
  ![expr0,expr1,expr2,expr3,expr4,expr5,expr6,expr7,expr8,expr9,expr10]

omit hv in
theorem accepted (i : Fin 11) :
    Expr.agrees 8 (program.getD i.val nul) (predicted i.val (windows i))=true := by
  fin_cases i
  · exact matches0
  · exact matches1
  · exact matches2
  · exact matches3
  · exact matches4
  · exact matches5
  · exact matches6
  · exact matches7
  · exact matches8
  · exact matches9
  exact matches10

theorem evaluate (i : Fin 11) :
    Thin.system (point v) (z.read v) (q.read v) (t.read v) (e.read v) i=
    if i.val=3 ∨ i.val=7 then value v (windows i) else v 0^3*v 2*value v (windows i) := by
  rw [←program_eq v hv,Expr.eq_of_agrees v hv (accepted i),predicted]
  split
  · rfl
  rw [Expr.read_mul]
  have h : o.read v=v 0^3*v 2 := value_atom v (by decide : 1<42) (by decide : 3<64)
  rw [h]
  rfl

#print axioms read_level
#print axioms read_clear
#print axioms program_eq
#print axioms accepted
#print axioms evaluate
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc

/-! All target slots carry their physical grade. The two highest odd labels use distinct input letters. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 104000
open Polynomial OrderedB BRowBridge Source
def targetIndex (i : ℕ) := if i=30 then 42 else 13+i

def exprLabel (j : ℕ) :=
  if j=29 then o*u else if j%2=0 then sym (targetIndex j-1) (32-j)
    else o*sym (targetIndex j-1) (29-j)

theorem target_check : (List.range 31).all
    (fun i => Expr.agrees 8 (slot Y i) (exprLabel i))=true := by decide +kernel

variable {A : Type} [CommRing A] (v : ℕ → A)

def labels (j : Fin 31) :=
  if j.val=29 then v 0^3*v 2*v 1 else if j.val%2=0 then v 0^(32-j.val)*v (targetIndex j.val)
    else v 0^3*v 2*(v 0^(29-j.val)*v (targetIndex j.val))

variable [Algebra ℚ A]
theorem sym_eq (i k : ℕ) (hi : i<42) (hk : k<64) :
    (sym i k).read v=v 0^k*v (i+1) := value_atom _ hi hk

theorem label_eq (j : Fin 31) : (exprLabel j.val).read v=labels v j := by
  have t : 0<targetIndex j.val ∧ targetIndex j.val≤42 := by
    unfold targetIndex
    split_ifs <;> omega
  have s (k : ℕ) (h : k<64) : (sym (targetIndex j.val-1) k).read v=v 0^k*v (targetIndex j.val) :=
    (sym_eq v _ k (by omega) h).trans (by rw [Nat.sub_add_cancel t.1])
  have m : o.read v=v 0^3*v 2 := sym_eq v 1 3 (by decide) (by decide)
  have n : u.read v=v 1 := by rw [u,sym_eq _ _ _ (by decide) (by decide),pow_zero,one_mul]
  rw [exprLabel,labels]
  split
  · rw [Expr.read_mul,m,n]
  split
  · exact s _ (by omega)
  rw [Expr.read_mul,m,s _ (by omega)]

theorem projected_target [Nontrivial A] (hv : v 0^(8+1)=0) :
    poly v Y=NormalB.target (labels v) := by
  rw [←NormalB.centered_series (centered v (by decide) topY)]
  apply congrArg NormalB.target
  funext j
  change (poly v Y).coeff j.val=labels v j
  rw [←slot_read,Expr.eq_of_agrees v hv
      (List.all_eq_true.mp target_check j.val (List.mem_range.mpr j.isLt)),label_eq]

omit [Algebra ℚ A] in
theorem labels_map {B : Type} [CommRing B] (φ : A →+* B) :
    φ ∘ labels v=labels (φ ∘ v) := by
  funext i
  by_cases e : i.val=29 <;> by_cases k : i.val%2=0 <;> simp [labels,e,k]

#print axioms target_check
#print axioms projected_target
#print axioms labels_map
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc

/-! Take one signed difference in the formal odd letter before reduction. The resulting rows carry a simultaneous sixth-power error bound. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
open MF25.ReflectionSixthPacket Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 62000000
set_option maxRecDepth 104000
open Polynomial OrderedB BRowBridge Source
section
open FiniteLayer
variable {A B : Type} [CommRing A] [CommRing B] [Algebra ℚ A] [Algebra ℚ B]

def lift (v : ℕ → A) (i : ℕ) : A[X] :=
  if i=2 then X else C (v i)

def plug (v : ℕ → A) (e : A) (i : ℕ) : A :=
  if i=2 then e else v i

def measure (v : ℕ → A) (i : Fin 11) := Thin.system (trial (NormalB.target (labels v)) (data v) (p.read v))
  (z.read v) (q.read v) (t.read v) (e.read v) i

def free (v : ℕ → A) (i : Fin 11) : A[X] := measure (lift v) i

theorem data_map (φ : A →ₐ[ℚ] B) (v : ℕ → A) :
    mapInput φ (data v)=data (φ ∘ v) := by
  simp only [data,mapInput,expr_map,map_one,map_zero]

theorem measure_map [Nontrivial A] (φ : A →ₐ[ℚ] B) (v : ℕ → A) (i : Fin 11) :
    φ (measure v i)=measure (φ ∘ v) i := by
  let y := NormalB.target (labels v)
  have h : Centered y 32 := NormalB.target_top _
  have w := Thin.system_map φ (trial y (data v) (p.read v)) h (prefix_top _ _ _)
    (z.read v) (q.read v) (t.read v) (e.read v) i
  rw [trial_map φ h,data_map] at w
  simp only [measure,y,NormalB.target_map,labels_map,expr_map] at w ⊢
  exact w.symm

theorem specialize [Nontrivial A] (v : ℕ → A) (b : A) (i : Fin 11) :
    (free v i).eval b=measure (plug v b) i := by
  let φ := rat (evalRingHom b)
  have e : φ ∘ lift v=plug v b := by
    funext k
    change (lift v k).eval b=_
    by_cases h : k=2 <;> simp [lift,plug,h]
  change φ (measure (lift v) i)=_
  rw [measure_map,e]

theorem free_map [Nontrivial A] (φ : A →ₐ[ℚ] B) (v : ℕ → A) (i : Fin 11) :
    (free v i).map φ.toRingHom=free (φ ∘ v) i := by
  let f := rat (Polynomial.mapRingHom φ.toRingHom)
  have e : f ∘ lift v=lift (φ ∘ v) := by
    funext k
    change (lift v k).map φ.toRingHom=_
    by_cases h : k=2 <;> simp [lift,h]
  change f (measure (lift v) i)=_
  rw [measure_map,e]
  rfl

def signedValue (v : ℕ → A) (i : Fin 11) :=
  if i.val=3 ∨ i.val=7 then (free v i).eval (v 2)
    else PolarLayer.symmSlope (v 2) (free v i)

theorem signed_map [Nontrivial A] (φ : A →ₐ[ℚ] B) (v : ℕ → A) (i : Fin 11) :
    φ (signedValue v i)=signedValue (φ ∘ v) i := by
  rw [signedValue,signedValue]
  split
  · have q : φ ((free v i).eval (v 2))=((free v i).map φ.toRingHom).eval (φ (v 2)) :=
      (eval_map_apply (p:=free v i) φ.toRingHom _).symm
    rw [q,free_map]
    rfl
  rw [PolarLayer.slope_map,free_map]
  rfl

open MultiplicationBudget.BReflection.TransferBase64
def good : RP → Bool
  | [] => true
  | (m,_)::p => decide ((m/64^2%64)%2=0) && good p

theorem good_windows (i : Fin 11) : good (windows i)=true := by
  fin_cases i <;> decide +kernel

variable (v : ℕ → A)
omit [Algebra ℚ A] in
theorem flipped : ∀ n j m : ℕ, (j≤2 → (m/64^(2-j)%64)%2=0) →
    evalMKey (plug v (-v 2)) n j m=evalMKey v n j m
  | 0,_,_,_ => rfl
  | n+1,j,m,h => by
    have e : (plug v (-v 2) j)^(m%64)=v j^(m%64) := by
      by_cases l : j=2
      · subst j
        have q := h le_rfl
        rw [Nat.sub_self,pow_zero,Nat.div_one] at q
        rw [plug,ite_eq_left rfl,show m%64=2*(m%64/2) by omega,pow_mul,pow_mul,neg_sq]
      rw [plug,ite_eq_right l]
    have k (u : j+1≤2) : (m/64/64^(2-(j+1))%64)%2=0 := by
      rw [Nat.div_div_eq_div_mul,←pow_succ',show 2-(j+1)+1=2-j by omega]
      exact h (by omega)
    rw [evalMKey,evalMKey,e,flipped n _ _ k]


theorem flip_value : ∀ p : RP, good p=true →
    value (plug v (-v 2)) p=value v p
  | [],_ => rfl
  | (m,c)::p,h => by
    rw [good,Bool.and_eq_true,decide_eq_true_eq] at h
    have e := flip_value p h.2
    unfold value at e ⊢
    rw [evalR,evalR,e,flipped v 43 0 _ (fun _ => h.1)]

theorem eval_lift (a : A) (p : RP) :
    (value (lift v) p).eval a=value (plug v a) p := by
  let f := rat (evalRingHom a)
  have q : f ∘ lift v=plug v a := by
    funext i
    change (lift v i).eval a=_
    by_cases h : i=2 <;> simp [lift,plug,h]
  change f (evalR 43 (lift v) p)=_
  rw [evalR_naturality,q]
  rfl

theorem at_self (p : RP) : (value (lift v) p).eval (v 2)=value v p := by
  have h : plug v (v 2)=v := by funext j;by_cases e : j=2 <;> simp [plug,e]
  rw [eval_lift,h]

def oddOffset (i : Fin 11) : ℕ := if i.val=3 ∨ i.val=7 then 0 else 3

theorem actual [Nontrivial A] (hv : v 0^(8+1)=0) (i : Fin 11) :
    signedValue v i=v 0^oddOffset i*value v (windows i) := by
  have z : lift v 0=C (v 0) := rfl
  have t : lift v 2=X := rfl
  have nil : lift v 0^(8+1)=0 := by rw [z,←map_pow,hv,map_zero]
  have q := evaluate (lift v) nil i
  rw [point,projected_target _ nil,z,t] at q
  change free v i=_ at q
  rw [signedValue,q,oddOffset]
  split
  · rw [pow_zero,one_mul,at_self]
  have e : (value (lift v) (windows i)).eval (-v 2)=(value (lift v) (windows i)).eval (v 2) := by
    rw [at_self,eval_lift,flip_value v _ (good_windows i)]
  rw [←map_pow,PolarLayer.slope_line _ _ _ e,at_self]


end
variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℚ A] (v : ℕ → A)

theorem approximate (hn : ¬IsUnit (v 0)) (i : Fin 11) :
    ∃ e : A, signedValue v i=v 0^oddOffset i*(value v (windows i)+v 0^6*e) := by
  let I : Ideal A := Ideal.span {v 0^9}
  let φ : A →ₐ[ℚ] A ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have iff0 (a : A) : φ a=0 ↔ v 0^9 ∣ a := Ideal.Quotient.eq_zero_iff_dvd _ _
  have nil : φ (v 0)^(8+1)=0 := by rw [←map_pow];exact (iff0 _).mpr dvd_rfl
  have nz : φ 1≠0 := by
    intro z
    have h : v 0 ∣ 1 := dvd_trans (dvd_pow_self _ (by decide : (9:ℕ)≠0)) ((iff0 1).mp z)
    exact hn (isUnit_iff_dvd_one.mpr h)
  let _ : Nontrivial (A ⧸ I) := ⟨⟨φ 1,0,nz⟩⟩
  have h : φ (signedValue v i-v 0^oddOffset i*value v (windows i))=0 := by
    rw [map_sub,signed_map,actual _ nil,map_mul,map_pow]
    have a : φ (value v (windows i))=value (φ ∘ v) (windows i) :=
      evalR_naturality 43 φ _ _
    rw [a]
    exact sub_self _
  obtain ⟨e,he⟩ := (iff0 _).mp h
  have s : oddOffset i=0 ∨ oddOffset i=3 := by unfold oddOffset;split <;> simp
  rcases s with j|j
  · refine ⟨v 0^3*e,?_⟩
    rw [j] at he ⊢
    linear_combination he
  refine ⟨e,?_⟩
  rw [j] at he ⊢
  linear_combination he


#print axioms measure_map
#print axioms specialize
#print axioms signed_map
#print axioms good_windows
#print axioms actual
#print axioms approximate
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Thin.Calc
