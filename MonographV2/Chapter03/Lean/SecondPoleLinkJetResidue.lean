import SecondFiniteBiJetProjectedRows
import SecondPoleLinkJetPair
import SecondPoleLinkJetTower
import SixthRatJetNaturality

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 180000

local instance secondPoleJetResidueTriple (R : Type) [CommRing R] : CommRing (DualNumber (DualNumber (DualNumber R))) :=
  MultiplicationBudget.BReflection.Semilinear.SecondPole.dualStepRing (DualNumber (DualNumber R))

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetRadix (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)


/-- Separate the 43 stored slots from the identically zero tail. -/
theorem chartByIndex {P : ℕ→Prop}
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14)
    (h15 : P 15)
    (h16 : P 16)
    (h17 : P 17)
    (h18 : P 18)
    (h19 : P 19)
    (h20 : P 20)
    (h21 : P 21)
    (h22 : P 22)
    (h23 : P 23)
    (h24 : P 24)
    (h25 : P 25)
    (h26 : P 26)
    (h27 : P 27)
    (h28 : P 28)
    (h29 : P 29)
    (h30 : P 30)
    (h31 : P 31)
    (h32 : P 32)
    (h33 : P 33)
    (h34 : P 34)
    (h35 : P 35)
    (h36 : P 36)
    (h37 : P 37)
    (h38 : P 38)
    (h39 : P 39)
    (h40 : P 40)
    (h41 : P 41)
    (h42 : P 42)
    (tail : ∀ k, P (k+43)) : ∀ j, P j
  | 0 => h0
  | 1 => h1
  | 2 => h2
  | 3 => h3
  | 4 => h4
  | 5 => h5
  | 6 => h6
  | 7 => h7
  | 8 => h8
  | 9 => h9
  | 10 => h10
  | 11 => h11
  | 12 => h12
  | 13 => h13
  | 14 => h14
  | 15 => h15
  | 16 => h16
  | 17 => h17
  | 18 => h18
  | 19 => h19
  | 20 => h20
  | 21 => h21
  | 22 => h22
  | 23 => h23
  | 24 => h24
  | 25 => h25
  | 26 => h26
  | 27 => h27
  | 28 => h28
  | 29 => h29
  | 30 => h30
  | 31 => h31
  | 32 => h32
  | 33 => h33
  | 34 => h34
  | 35 => h35
  | 36 => h36
  | 37 => h37
  | 38 => h38
  | 39 => h39
  | 40 => h40
  | 41 => h41
  | 42 => h42
  | k+43 => tail k

#print axioms chartByIndex

def cutKey : ℕ → ℕ → ℕ → ℕ
  | 0,_,_ => 0
  | n+1,i,m =>
    (if i=7 ∨ i=20 then 0 else m%64)+64*cutKey n (i+1) (m/64)

def markOrder (n i m : ℕ) := finiteBiDegree 8 n i m+finiteBiDegree 9 n i m+
  finiteBiDegree 20 n i m

def markAt (z : ℕ→E) (c p e : E) (i : ℕ) :=
  if i=7 then c else if i=8 ∨ i=9 then p*z i else if i=20 then p*e else z i

omit [Nontrivial E] [Algebra ℚ E] in
theorem eval_cut_digit (z : ℕ→E) (n i k a : ℕ) (ha : a<64) :
    evalMKey z (n+1) i (a+64*k)=z i^a*evalMKey z n (i+1) k := by
  rw [evalMKey,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ha,
    Nat.add_mul_div_left _ _ (by decide : 0<64),Nat.div_eq_of_lt ha,zero_add]

omit [Nontrivial E] [Algebra ℚ E] in
theorem eval_markAt (z : ℕ→E) (c p e : E) : ∀ n i m,
    evalMKey (markAt z c p e) n i m=
      c^(finiteBiDegree 7 n i m)*p^(markOrder n i m)*e^(finiteBiDegree 20 n i m)*
      evalMKey z n i (cutKey n i m)
  | 0,_,_ => by simp [markOrder,finiteBiDegree,evalMKey]
  | n+1,i,m => by
    have h : (if i=7 ∨ i=20 then 0 else m%64)<64 := by split <;> omega
    rw [evalMKey,eval_markAt z c p e n (i+1) (m/64),cutKey,eval_cut_digit _ _ _ _ _ h]
    by_cases a : i=7
    · subst i
      norm_num [markOrder,finiteBiDegree,markAt,pow_add]
      ring
    by_cases b : i=20
    · subst i
      norm_num [markOrder,finiteBiDegree,markAt,pow_add,mul_pow]
      ring
    by_cases f : i=8
    · subst i
      norm_num [markOrder,finiteBiDegree,markAt,pow_add,mul_pow]
      ring
    by_cases g : i=9
    · subst i
      norm_num [markOrder,finiteBiDegree,markAt,pow_add,mul_pow]
      ring
    simp only [markOrder,finiteBiDegree,markAt,a,b,f,g,or_self,ite_false,zero_add]
    ring

def pickLayer (b d e : ℕ) : RP → RP
  | [] => []
  | (m,q)::rest =>
    let tail := pickLayer b d e rest
    if (if finiteBiDegree 7 41 0 m=0 then 0 else 1)=b ∧
        markOrder 41 0 m=d ∧ finiteBiDegree 20 41 0 m=e
    then (cutKey 41 0 m,q)::tail else tail

omit [Nontrivial E] [Algebra ℚ E] in
theorem marked_scalar (p h e : E) (hp : p^2=0) (j k l : ℕ) (hl : l≤k) :
    p*h*(0^j*p^k*e^l)+(1^j*p^k*e^l-0^j*p^k*e^l)-
      (1^j*0^k*e^l-0^j*0^k*e^l)=
    p*(h*(if (if j=0 then 0 else 1)=0 ∧ k=0 ∧ l=0 then 1 else 0)+
      (if (if j=0 then 0 else 1)=1 ∧ k=1 ∧ l=0 then 1 else 0)+
      e*(if (if j=0 then 0 else 1)=1 ∧ k=1 ∧ l=1 then 1 else 0)) := by
  by_cases hj : j=0
  · subst j
    by_cases hk : k=0
    · subst k
      have h₀ : l=0 := by omega
      subst l
      simp
    obtain ⟨s,hs⟩ := Nat.exists_eq_succ_of_ne_zero hk
    subst k
    simp
    rw [pow_succ',←mul_assoc,←mul_assoc,show p*h*p=p^2*h by ring,hp]
    ring
  rw [zero_pow hj,one_pow]
  by_cases hk : k=0
  · subst k
    simp [hj]
  by_cases h₁ : k=1
  · subst k
    rcases (show l=0 ∨ l=1 by omega) with rfl|rfl <;> simp [hj]
  have h₂ : p^k=0 := by
    rw [show k=2+(k-2) by omega,pow_add,hp,zero_mul]
  simp [hj,hk,h₁,h₂]

#print axioms cutKey
#print axioms markOrder
#print axioms markAt
#print axioms eval_cut_digit
#print axioms eval_markAt
#print axioms pickLayer
#print axioms marked_scalar
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetLayerPull (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)


omit [Nontrivial E] in
theorem layer_step (z : ℕ→E) (b d e m : ℕ) (q : ℚ) (r : RP) :
    evalR 41 z (pickLayer b d e ((m,q)::r))=
      algebraMap ℚ E q*evalMKey z 41 0 (cutKey 41 0 m)*
        (if (if finiteBiDegree 7 41 0 m=0 then 0 else 1)=b ∧
             markOrder 41 0 m=d ∧ finiteBiDegree 20 41 0 m=e then 1 else 0)+
      evalR 41 z (pickLayer b d e r) := by
  rw [pickLayer]
  by_cases k : (if finiteBiDegree 7 41 0 m=0 then 0 else 1)=b ∧
      markOrder 41 0 m=d ∧ finiteBiDegree 20 41 0 m=e
  · rw [ite_eq_left k,ite_eq_left k,mul_one,evalR]
  rw [ite_eq_right k,ite_eq_right k,mul_zero,zero_add]

omit [Nontrivial E] in
theorem layer_marked (z : ℕ→E) (p h e : E) (hp : p^2=0) (r : RP) :
    p*h*evalR 41 (markAt z 0 p e) r+
      (evalR 41 (markAt z 1 p e) r-evalR 41 (markAt z 0 p e) r)-
      (evalR 41 (markAt z 1 0 e) r-evalR 41 (markAt z 0 0 e) r)=
    p*(h*evalR 41 z (pickLayer 0 0 0 r)+evalR 41 z (pickLayer 1 1 0 r)+
      e*evalR 41 z (pickLayer 1 1 1 r)) := by
  induction r with
  | nil => simp [pickLayer,evalR]
  | cons a r ih =>
    obtain ⟨m,q⟩ := a
    have hq := marked_scalar p h e hp (finiteBiDegree 7 41 0 m) (markOrder 41 0 m)
      (finiteBiDegree 20 41 0 m) (Nat.le_add_left _ _)
    rw [layer_step,layer_step,layer_step]
    simp only [evalR,eval_markAt]
    linear_combination ih+algebraMap ℚ E q*evalMKey z 41 0 (cutKey 41 0 m)*hq

omit [Nontrivial E] in
theorem jet_assignment_change (y : Fin 31→E) (u : Fin 10→E) (p x d c : E) :
    let z := biChartAssignment y u x d
    biChartAssignment y (jetInputs u p (jetMark y u p x d) c) x d=
      markAt z c p (x*evalR 41 z biProjectedRow2) := by
  have h₃ : 3*algebraMap ℚ E (1/3)=1 := by
    rw [←map_ofNat (algebraMap ℚ E) 3,←map_mul]
    norm_num
  let H := evalR 41 (biChartAssignment y u x d) biProjectedRow2
  have h20 : 3*(p*x*(algebraMap ℚ E (1/3)*H))=p*(x*H) := by
    linear_combination p*x*H*h₃
  apply _root_.funext
  refine chartByIndex rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl h20 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
  intro k
  rw [markAt,ite_eq_right (by omega : k+43≠7),ite_eq_right (by omega : ¬(k+43=8 ∨ k+43=9)),
    ite_eq_right (by omega : k+43≠20)]
  rfl

def jetLowValue (z : ℕ→E) (h : E) (r : RP) :=
  h*evalR 41 z (pickLayer 0 0 0 r)+evalR 41 z (pickLayer 1 1 0 r)+
    z 4*evalR 41 z biProjectedRow2*evalR 41 z (pickLayer 1 1 1 r)

omit [Nontrivial E] in
theorem layer_actual (y : Fin 31→E) (u : Fin 10→E) (p x d h : E) (hp : p^2=0)
    (i : Fin 7) :
    jetLower y u p x d (p*h) i-jetLower y u 0 x d 0 i=
    p*jetLowValue (biChartAssignment y u x d) h (jetLowRP i) := by
  let z := biChartAssignment y u x d
  unfold jetLower jetCut
  simp only [jet_assignment_change,zero_mul,zero_add]
  exact layer_marked z p h (x*evalR 41 z biProjectedRow2) hp _

#print axioms layer_step
#print axioms layer_marked
#print axioms jet_assignment_change
#print axioms jetLowValue
#print axioms layer_actual
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetDrop (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)


def jetDrop (j : ℕ) (r : RP) : RP := r.filter (fun a => digit64 a.1 j==0)

omit [Nontrivial E] [Algebra ℚ E] in
theorem jet_key_drop (z w : ℕ→E) (p : E) :
    ∀ n i j k : ℕ, j<n → (∀ a, a≠i+j → z a=w a) → p*z (i+j)=0 →
    p*evalMKey z n i k=if digit64 k j=0 then p*evalMKey w n i k else 0
  | 0,_,_,_,hj,_,_ => by omega
  | n+1,i,0,k,_,h,he => by
    rw [evalMKey,evalMKey,digit64]
    by_cases hk : k%64=0
    · have h' : ∀ a, i+1≤a → z a=w a := fun a ha => h a (by omega)
      have aux : ∀ r b m : ℕ, i+1≤b → evalMKey z r b m=evalMKey w r b m := by
        intro r
        induction r with
        | zero => intros;rfl
        | succ r ih =>
          intro b m hb
          rw [evalMKey,evalMKey,h' _ hb,ih _ _ (by omega)]
      rw [hk,aux _ _ _ (by omega),ite_eq_left rfl,pow_zero,pow_zero]
    rw [Nat.add_zero] at he
    rw [ite_eq_right hk,show k%64=k%64-1+1 by omega,pow_succ,mul_comm _ (z i),
      ←mul_assoc,←mul_assoc,he,zero_mul,zero_mul]
  | n+1,i,j+1,k,hj,h,he => by
    have hq : i+(j+1)=i+1+j := by omega
    have hi : z i=w i := h i (by omega)
    rw [hq] at h he
    rw [evalMKey,evalMKey,hi,mul_left_comm p,mul_left_comm p (w i^_),
      jet_key_drop z w p n (i+1) j (k/64) (by omega) h he,digit64]
    split <;> first | rfl | exact mul_zero _

omit [Nontrivial E] in
theorem jet_drop_mul (z w : ℕ→E) (p : E) (j : ℕ) (hj : j<41) (r : RP)
    (he : p*z j=0) (h : ∀ a, a≠j → z a=w a) :
    p*evalR 41 z r=p*evalR 41 w (jetDrop j r) := by
  induction r with
  | nil => rfl
  | cons t r ih =>
    obtain ⟨k,c⟩ := t
    have aux := jet_key_drop z w p 41 0 j k hj (by rwa [zero_add]) (by rwa [zero_add])
    rw [evalR,mul_add,ih,mul_left_comm p,aux]
    unfold jetDrop
    rw [List.filter_cons]
    by_cases hk : digit64 k j=0
    · rw [ite_eq_left hk,ite_eq_left (beq_iff_eq.mpr hk),evalR,mul_add,mul_left_comm p]
    rw [ite_eq_right hk,ite_eq_right (fun h => hk (beq_iff_eq.mp h)),mul_zero,zero_add]

omit [Nontrivial E] in
theorem jet_drop_4 (y : Fin 31→E) (u : Fin 10→E) (p x d : E) (hp : p^2=0) (r : RP) :
    p*evalR 41 (biChartAssignment y u (p*x) d) r=
      p*evalR 41 (biChartAssignment y u x d) (jetDrop 4 r) := by
  apply jet_drop_mul _ _ _ 4 (by decide)
  · change p*(p*x)=0
    rw [←mul_assoc,←pow_two,hp,zero_mul]
  refine chartByIndex (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun h=>False.elim (h rfl))
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _ _=>rfl)

omit [Nontrivial E] in
theorem jet_drop_6 (y : Fin 31→E) (u : Fin 10→E) (p x d : E) (r : RP) :
    p*evalR 41 (biChartAssignment y u x 0) r=
      p*evalR 41 (biChartAssignment y u x d) (jetDrop 6 r) := by
  apply jet_drop_mul _ _ _ 6 (by decide)
  · exact mul_zero _
  refine chartByIndex (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun h=>False.elim (h rfl))
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _=>rfl)
    (fun _ _=>rfl)

def jetTail (z : ℕ→E) (r : RP) :=
  (z 4-1)*evalR 41 z (jetDrop 6 (jetDrop 4 r))+evalR 41 z (jetDrop 4 r)

def jetHighValue (z : ℕ→E) : Fin 7→E :=
  let H := evalR 41 z biProjectedRow2
  let J := evalR 41 z biProjectedRow1
  ![0,0,0,z 4*J,jetTail z chartPacked044Value680,jetTail z chartPacked044Value681,
    jetTail z chartPacked044Value682+z 6*J-z 4*H*z 5]

omit [Nontrivial E] in
theorem jet_high_reduced (y : Fin 31→E) (u : Fin 10→E) (p x d : E) (hp : p^2=0) (i : Fin 7) :
    jetUpper y u p x d i=p*jetHighValue (biChartAssignment y u x d) i := by
  have close (a b J H r : E) (ht : p*a=p*b) :
      p*(a+d*J)-algebraMap ℚ E (1/2)*(p*x)*H*(2*r+p*d)=p*(b+d*J-x*H*r) := by
    have h₂ : algebraMap ℚ E (1/2)*2=1 := by
      rw [←map_ofNat (algebraMap ℚ E) 2,←map_mul]
      norm_num
    linear_combination ht-p*x*H*r*h₂-algebraMap ℚ E (1/2)*x*H*d*hp
  let z := biChartAssignment y u x d
  have ht (r : RP) : p*((x-1)*evalR 41 (biChartAssignment y u (p*x) 0) r+
      evalR 41 (biChartAssignment y u (p*x) d) r)=p*jetTail z r := by
    change _=p*((x-1)*evalR 41 z (jetDrop 6 (jetDrop 4 r))+evalR 41 z (jetDrop 4 r))
    rw [mul_add,mul_left_comm p,jet_drop_4 _ _ _ _ 0 hp,
      jet_drop_6 _ _ _ _ d,jet_drop_4 _ _ _ _ d hp]
    unfold z
    ring
  fin_cases i
  · exact (mul_zero p).symm
  · exact (mul_zero p).symm
  · exact (mul_zero p).symm
  · rfl
  · exact ht chartPacked044Value680
  · exact ht chartPacked044Value681
  let J := evalR 41 z biProjectedRow1
  let H := evalR 41 z biProjectedRow2
  let r := chartPacked044Value682
  change p*((x-1)*evalR 41 (biChartAssignment y u (p*x) 0) r+
      evalR 41 (biChartAssignment y u (p*x) d) r+d*J)-
      algebraMap ℚ E (1/2)*(p*x)*H*(2*u 5+p*d)=p*(jetTail z r+d*J-x*H*u 5)
  exact close _ (jetTail z r) J H (u 5) (ht r)

#print axioms jetDrop
#print axioms jet_key_drop
#print axioms jet_drop_mul
#print axioms jet_drop_4
#print axioms jet_drop_6
#print axioms jetTail
#print axioms jetHighValue
#print axioms jet_high_reduced
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 520000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetResidue (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [CommRing E] [Nontrivial E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)


def jetValues (z : ℕ→E) (h : E) (i : Fin 7) :=
  jetLowValue z h (jetLowRP i)+jetHighValue z i

theorem jet_pair_square_zero (y : Fin 31→E) (u : Fin 10→E) (p x d h : E)
    (hp : p^2=0)
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
      ((finiteConstantPaired (NormalB.target (fun j => finiteJetMonomial j.val (y j)))
        (pairedLine (finiteLowRowJet u) (finiteJetMonomial 0 p)
          (finiteJetMonomial 0 x) (finiteJetMonomial 0 d))
        (finiteJetMonomial 0 p*finiteJetMonomial 0 h)).coeff (finiteLowDegree i))=0)
    (i : Fin 7) : p*jetValues (biChartAssignment y u x d) h i=0 := by
  have h₀ := jet_pair_read y u p x d (p*h)
    (by rw [hp,zero_mul]) (by rw [hp,zero_mul]) (by rw [hp,zero_mul])
    (by
      rw [map_mul finiteBiScalar p h]
      exact hz) i
  rw [layer_actual y u p x d h hp,jet_high_reduced y u p x d hp,←mul_add] at h₀
  exact h₀

variable {F : Type} [CommRing F] [Algebra ℚ F]

omit [Nontrivial E] in
theorem jet_assign_map (φ : E →ₐ[ℚ] F) (y : Fin 31→E) (u : Fin 10→E) (x d : E) :
    φ ∘ biChartAssignment y u x d=biChartAssignment (φ ∘ y) (φ ∘ u) (φ x) (φ d) := by
  apply _root_.funext
  refine chartByIndex ?_ ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl ?_ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (fun _=>map_zero φ) <;>
    simp [biChartAssignment,map_ofNat]

omit [Nontrivial E] in
theorem jet_values_map (φ : E →ₐ[ℚ] F) (z : ℕ→E) (h : E) (i : Fin 7) :
    φ (jetValues z h i)=jetValues (φ ∘ z) (φ h) i := by
  have low : φ (jetLowValue z h (jetLowRP i))=jetLowValue (φ ∘ z) (φ h) (jetLowRP i) := by
    simp only [jetLowValue,map_add,map_mul,evalR_naturality,Function.comp_apply]
  have t (r : RP) : φ (jetTail z r)=jetTail (φ ∘ z) r := by
    simp only [jetTail,map_add,map_mul,map_sub,map_one,evalR_naturality,Function.comp_apply]
  unfold jetValues
  rw [map_add,low]
  congr 1
  fin_cases i
  · exact map_zero _
  · exact map_zero _
  · exact map_zero _
  · change φ (z 4*evalR 41 z biProjectedRow1)=φ (z 4)*evalR 41 (φ ∘ z) biProjectedRow1
    rw [map_mul,evalR_naturality]
  · exact t chartPacked044Value680
  · exact t chartPacked044Value681
  change φ (jetTail z chartPacked044Value682+z 6*evalR 41 z biProjectedRow1-
    z 4*evalR 41 z biProjectedRow2*z 5)=jetTail (φ ∘ z) chartPacked044Value682+
    φ (z 6)*evalR 41 (φ ∘ z) biProjectedRow1-φ (z 4)*evalR 41 (φ ∘ z) biProjectedRow2*φ (z 5)
  rw [map_sub,map_add,t,map_mul,map_mul,map_mul,evalR_naturality,evalR_naturality]

def jetFst : DualNumber E →ₐ[ℚ] E where
  toFun := TrivSqZeroExt.fst
  map_zero' := rfl
  map_one' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun _ _ => rfl
  commutes' := fun _ => rfl

variable {I : Type} [CommRing I]

theorem jet_tangent_residue (ρ : I →+* E) (y : Fin 31→I) (u : Fin 10→I) (x d h : I)
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
      ((finiteConstantPaired (NormalB.target (fun j => finiteJetMonomial j.val (frozen ρ (y j))))
        (pairedLine (finiteLowRowJet (frozen ρ ∘ u)) (epsilonLine ρ)
          (finiteJetMonomial 0 (frozen ρ x)) (finiteJetMonomial 0 (frozen ρ d)))
        (epsilonLine ρ*finiteJetMonomial 0 (frozen ρ h))).coeff (finiteLowDegree i))=0)
    (i : Fin 7) : jetValues (biChartAssignment (ρ ∘ y) (ρ ∘ u) (ρ x) (ρ d)) (ρ h) i=0 := by
  let p := finiteScaleJet ρ X
  have he : p=DualNumber.eps := by
    apply TrivSqZeroExt.ext
    · change ρ ((X:I[X]).coeff 0)=0
      rw [coeff_X,ite_eq_right (by decide),map_zero]
    change ρ ((X:I[X]).coeff 1)=1
    rw [coeff_X,ite_eq_left rfl,map_one]
  have hp : p^2=0 := by rw [he,DualNumber.eps_pow_two]
  have lift := @jet_pair_square_zero (DualNumber E) (inferInstanceAs (CommRing (DualNumber E)))
    (inferInstanceAs (Nontrivial (DualNumber E))) (inferInstanceAs (Algebra ℚ (DualNumber E)))
  have ha := lift (frozen ρ ∘ y) (frozen ρ ∘ u) p
    (frozen ρ x) (frozen ρ d) (frozen ρ h) hp hz i
  let φ : DualNumber E →ₐ[ℚ] E := jetFst
  have hf (t : I) : φ (frozen ρ t)=ρ t := by rw [frozen,finiteScaleJet_C];rfl
  have hm (v : DualNumber E) (hv : p*v=0) : φ v=0 := by
    rw [he] at hv
    have hh := congrArg TrivSqZeroExt.snd hv
    rw [DualNumber.snd_mul,DualNumber.fst_eps,DualNumber.snd_eps,zero_mul,zero_add,one_mul] at hh
    exact hh
  have hh := hm _ ha
  rw [jet_values_map,jet_assign_map,hf,hf,hf,
    show φ ∘ (frozen ρ ∘ y)=ρ ∘ y from _root_.funext fun j => hf _,
    show φ ∘ (frozen ρ ∘ u)=ρ ∘ u from _root_.funext fun j => hf _] at hh
  exact hh

#print axioms jetValues
#print axioms jet_pair_square_zero
#print axioms jet_assign_map
#print axioms jet_values_map
#print axioms jetFst
#print axioms jet_tangent_residue
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
