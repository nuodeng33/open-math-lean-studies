import FirstPeakLayerRoots
import FirstPeakSixFamily
import FirstPoleBase
import BRowNaturalFull
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Specialize the original eleven rows twice, with signed odd labels. The constant and both original quotient coefficients remain independent. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket.Dilation
variable {A F K : Type} [CommRing A] [CommRing F] [Field K]
    [Algebra ℚ A] [Algebra ℚ F] [CharZero K]

def vary (w : RowInput A) (z : A) :=
  {w with b:=z*w.b,g:=z*w.g,r:=z*w.r}

def family (u : Fin 31 → A) (w : RowInput A) (z : A) (i : Fin 11) :=
  rows (NormalB.target (Direction.labels u z)) (vary w z) i

def rowPoly (u : Fin 31 → A) (w : RowInput A) (i : Fin 11) : A[X] :=
  family (C ∘ u) (mapInput (rat C) w) X i

theorem family_map [Nontrivial A] (φ : A →ₐ[ℚ] F)
    (u : Fin 31 → A) (w : RowInput A) (z : A) (i : Fin 11) :
    φ (family u w z i)=family (φ ∘ u) (mapInput φ w) (φ z) i := by
  have a := congrFun (rows_map φ (NormalB.target_top (Direction.labels u z)) (vary w z)) i
  have b : mapInput φ (vary w z)=vary (mapInput φ w) (φ z) := by simp [mapInput,vary]
  rw [Function.comp_apply,Direction.labels_map,b] at a
  exact a

theorem universal [Nontrivial A] (f : A[X] →+* F) (φ : A →+* F) (e : ∀ a, f (C a)=φ a)
    (u : Fin 31 → A) (w : RowInput A) (i : Fin 11) :
    f (rowPoly u w i)=family (φ ∘ u) (mapInput (rat φ) w) (f X) i := by
  let v := rat f
  have h : mapInput v (mapInput (rat C) w)=mapInput (rat φ) w := by
    simp only [mapInput,v,rat,AlgHom.coe_mk,e]
  have a : v ∘ (C ∘ u)=φ ∘ u := funext fun j => e (u j)
  change v (family (C ∘ u) (mapInput (rat C) w) X i)=_
  rw [family_map,a,h]
  rfl

theorem specialized [Nontrivial A] (u : Fin 31 → A) (w : RowInput A) (z : A) (i : Fin 11) :
    (rowPoly u w i).eval z=family u w z i := by
  have h := universal (evalRingHom z) (RingHom.id A) (fun _ => eval_C) u w i
  rw [show (evalRingHom z) X=z from eval_X] at h
  exact h

theorem sign_action (u : Fin 31 → K) (w : RowInput K) (z : K) (i : Fin 11) :
    family u w (-z) i=if evenSlot i then family u w z i else -family u w z i := by
  have n : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have a : dilate (-1) (vary w z)=vary w (-z) := by norm_num [dilate,vary]
  have ms (j : ℕ) (hj : j≤20) :
      (secS (NormalB.target (Direction.labels u (-z))) (vary w (-z))).coeff j=
      (-1)^(20-j)*(secS (NormalB.target (Direction.labels u z)) (vary w z)).coeff j := by
    rw [←a,←Direction.opposite_target,S_dilates n (NormalB.target_top _),exact_slot n _ _ hj]
  have mr (j : ℕ) (hj : j≤32) :
      (secRsub (NormalB.target (Direction.labels u (-z))) (vary w (-z))).coeff j=
      (-1)^(32-j)*(secRsub (NormalB.target (Direction.labels u z)) (vary w z)).coeff j := by
    rw [←a,←Direction.opposite_target,Rsub_dilates n (NormalB.target_top _),exact_slot n _ _ hj]
  fin_cases i
  · have v := ms 7 (by decide)
    norm_num at v
    rw [ite_eq_right (by decide)]
    exact v
  · have v := ms 6 (by decide)
    norm_num at v
    rw [ite_eq_left (by decide)]
    exact v
  · have v := ms 5 (by decide)
    norm_num at v
    rw [ite_eq_right (by decide)]
    exact v
  · have v := ms 3 (by decide)
    norm_num at v
    rw [ite_eq_right (by decide)]
    exact v
  · have v := mr 11 (by decide)
    norm_num at v
    rw [ite_eq_right (by decide)]
    exact v
  · have v := mr 10 (by decide)
    norm_num at v
    rw [ite_eq_left (by decide)]
    exact v
  · have v := mr 9 (by decide)
    norm_num at v
    rw [ite_eq_right (by decide)]
    exact v
  · have v := mr 7 (by decide)
    norm_num at v
    rw [ite_eq_right (by decide)]
    exact v
  · have v := mr 6 (by decide)
    norm_num at v
    rw [ite_eq_left (by decide)]
    exact v
  · have v := mr 5 (by decide)
    norm_num at v
    rw [ite_eq_right (by decide)]
    exact v
  · have v := mr 3 (by decide)
    norm_num at v
    rw [ite_eq_right (by decide)]
    exact v

#print axioms family_map
#print axioms specialized
#print axioms sign_action
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer

/-! The signed first-pencil solution in the given valuation ring produces the equations required in the eighth-order quotient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
open Polynomial OrderedB BRowBridge
variable {A F K : Type} [CommRing A] [CommRing F] [Field K]
    [Algebra ℚ A] [Algebra ℚ F] [CharZero K]

theorem pass_to_quotient [IsDomain A] [CharZero A]
    (φ : A →ₐ[ℚ] F) (ι : A →ₐ[ℚ] K) (inj : Function.Injective ι)
    (u : Fin 31 → A) (w : RowInput A) (z y : A)
    (hz : φ z^(7+1)=0) (ny : y≠0) (dy : z^3 ∣ y)
    (h : ∀ i, family (ι ∘ u) (mapInput ι w) (ι y) i=0) :
    Fit (φ z) (NormalB.target (Direction.labels (φ ∘ u) ((φ z)^3)))
      (vary (mapInput φ w) ((φ z)^3)) := by
  intro i
  let p := rowPoly u w i
  let g := fun r => family (ι ∘ u) (mapInput ι w) r i
  have eval (r : A) : ι (p.eval r)=g (ι r) := by
    unfold p
    rw [specialized,family_map]
  have hp : p.eval y=0 := inj (by rw [eval,map_zero];exact h i)
  have hn : p.eval (-y)=0 := by
    apply inj
    rw [eval,map_neg,map_zero]
    unfold g
    rw [sign_action,h]
    split <;> simp
  have h0 (hi : ¬evenSlot i) : p.eval 0=0 := by
    apply inj
    rw [eval,map_zero]
    have e := sign_action (ι ∘ u) (mapInput ι w) 0 i
    rw [neg_zero,ite_eq_right hi] at e
    unfold g
    linear_combination e/2
  obtain ⟨q,hq⟩ := valid_scale p i ny dy hp hn h0
  have a := congrArg φ hq
  unfold p at a
  rw [specialized,map_mul,apply_ite φ,map_one,map_pow,family_map,map_pow,map_mul,
    map_pow,show φ z^8=0 from hz,zero_mul] at a
  exact a

#print axioms pass_to_quotient
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer

/-! Package the exact physical data into weighted coordinates. All omitted target coefficients have order at least eight. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
open Polynomial OrderedB BRowBridge
variable {A F : Type} [CommRing A] [CommRing F] [Algebra ℚ A] [Algebra ℚ F]

def index (j : ℕ) : ℕ :=
  if j=30 then 11 else if j=28 then 13 else if j=27 then 12 else
  if j=26 then 15 else if j=25 then 14 else 16+j

def weight (j : ℕ) := if j%2=0 then 32-j else 29-j

def targetWord (x : ℕ → A) (j : Fin 31) : A :=
  if j.val=29 then 1 else x 0^weight j.val*x (index j.val)

def column (x : ℕ → A) : RowInput A :=
  ⟨x 0^2*x 1,x 0^3*x 2+algebraMap ℚ A (2/5),x 0*x 3,1,x 0^4*x 5,
    x 0*x 6,x 0^2*x 7,x 0^2*x 8,x 9,x 0*x 4,x 0^2*x 10⟩

theorem target_map (φ : A →ₐ[ℚ] F) (x : ℕ → A) :
    φ ∘ targetWord x=targetWord (φ ∘ x) := by
  funext j
  by_cases e : j.val=29 <;> simp [targetWord,e]

theorem column_map (φ : A →ₐ[ℚ] F) (x : ℕ → A) :
    mapInput φ (column x)=column (φ ∘ x) := by
  simp [mapInput,column,φ.commutes]

theorem data_eq (x : ℕ → A) : data x=vary (column x) (x 0^3) := by
  simp only [data,vary,column,Ast,Bst,Gst,Xst,Tst,Ust,Cst,Sst,Rst,Expr.read_add,
    Expr.read_mul,num_read,read_z _ 3 (by decide),
    read_entry x 0 2 (by decide) (by decide),
    read_entry x 1 6 (by decide) (by decide),
    read_entry x 2 1 (by decide) (by decide),
    read_entry x 3 1 (by decide) (by decide),
    read_entry x 4 7 (by decide) (by decide),
    read_entry x 5 1 (by decide) (by decide),
    read_entry x 6 2 (by decide) (by decide),
    read_entry x 7 2 (by decide) (by decide),
    read_entry x 8 0 (by decide) (by decide),
    read_entry x 9 5 (by decide) (by decide)]
  congr 1 <;> ring

omit [Algebra ℚ A] in
theorem tagged (x : ℕ → A) (j : Fin 31) :
    Direction.labels (targetWord x) (x 0^3) j=
      if j.val=29 then x 0^3 else x 0^(32-j.val)*x (index j.val) := by
  by_cases h : j.val=29
  · simp [Direction.labels,targetWord,h]
  by_cases g : j.val%2=0
  · simp [Direction.labels,targetWord,h,g,weight]
  rw [Direction.labels,ite_eq_right g,targetWord,ite_eq_right h,ite_eq_right h,
    weight,ite_eq_right g,←mul_assoc,←pow_add,show 3+(29-j.val)=32-j.val by omega]

theorem target_eq [Nontrivial A] (x : ℕ → A) (hx : x 0^(7+1)=0) :
    poly x Y=NormalB.target (Direction.labels (targetWord x) (x 0^3)) := by
  rw [←NormalB.centered_series (centered x (by decide) topY)]
  apply congrArg NormalB.target
  funext j
  have e := Expr.eq_of_agrees x hx
    (List.all_eq_true.mp yslots j.val (List.mem_range.mpr (by omega)))
  change (poly x Y).coeff j.val=_
  rw [←slot_read,e,tagged]
  by_cases small : j.val<25
  · have v : x 0^(32-j.val)=0 := by
      rw [show 32-j.val=(7+1)+(24-j.val) by omega,pow_add,hx,zero_mul]
    rw [Yst,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      ite_eq_right (by omega),read_zero,ite_eq_right (by omega),v,zero_mul]
  rcases (show j.val=25 ∨ j.val=26 ∨ j.val=27 ∨ j.val=28 ∨ j.val=29 ∨ j.val=30 by omega) with
    h|h|h|h|h|h <;>
    norm_num [Yst,h,index,read_entry,read_z]

#print axioms target_map
#print axioms column_map
#print axioms data_eq
#print axioms target_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer

/-! Actual ordered solutions over the integral representatives force the eleven explicit leading equations. The quotient ring need not be a field. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 4200000
set_option maxRecDepth 48000
variable {A F K : Type} [CommRing A] [IsDomain A] [CharZero A] [Algebra ℚ A]
    [Field F] [CharZero F] [Field K] [CharZero K]

theorem initial (ι : A →ₐ[ℚ] K) (inj : Function.Injective ι)
    (ψ : A →ₐ[ℚ] F) (x : ℕ → A) (y : A) (nx : x 0≠0) (hx : ψ (x 0)=0)
    (ny : y≠0) (dy : x 0^3 ∣ y)
    (e : ∀ i, family (targetWord (ι ∘ x)) (column (ι ∘ x)) (ι y) i=0) :
    Heads (ψ ∘ x) := by
  let I : Ideal A := Ideal.span {x 0^8}
  let φ : A →ₐ[ℚ] A ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have iff0 (a : A) : φ a=0 ↔ x 0^8 ∣ a := Ideal.Quotient.eq_zero_iff_dvd _ _
  have nil : φ (x 0)^(7+1)=0 := by
    rw [←map_pow]
    exact (iff0 _).mpr dvd_rfl
  have link : Link x φ ψ := ⟨nx,nil,hx,fun a => (iff0 a).mp⟩
  have nz : φ 1≠0 := by
    intro v
    have t := link.leading (k:=0) (by decide) 1 (by rw [v,mul_zero])
    exact one_ne_zero ((map_one ψ).symm.trans t)
  let _ : Nontrivial (A ⧸ I) := ⟨⟨φ 1,0,nz⟩⟩
  have m := pass_to_quotient φ ι inj (targetWord x) (column x) (x 0) y nil ny dy
    (by rw [target_map,column_map];exact e)
  rw [target_map,column_map] at m
  apply read_all link
  apply unwrap (φ ∘ x) nil
  rw [target_eq _ nil,data_eq]
  exact m

#print axioms initial
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
