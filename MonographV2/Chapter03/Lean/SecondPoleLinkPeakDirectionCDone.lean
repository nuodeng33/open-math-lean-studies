import SecondPoleLinkPeakDirectionRowAgreement
import SecondPoleLinkPeakDirectionCMatrix
import SecondPoleLinkPeakDirectionRequirements
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch03
import SecondPoleLinkPeakDirectionPins

/- The four refined c-pole systems use the same nine formulas. Every
coordinate order, row and coefficient is matched before applying the
archived unit ideal certificate. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


namespace CodesC

def rowList : List (Fin 9) := [0,1,2,3,4,5,6,7,8]
def check {n : ℕ} (slot : Fin 11→Fin (n+2)) (fuel : ℕ) (ps : List ℕ) :=
  rowList.all (fun i=>Balanced.digitCheck slot (matrix i)) &&
    decide ((rowList.map fun i=>Balanced.packedRow slot (matrix i))=
      ps.map (fun u=>Ninth.scaledArchive (unpackSPoly fuel u)))

variable {K : Type} [Field K] [CharP K 31] {z : Fin 11→K} {β η l : K}

theorem reject {n : ℕ} {slot : Fin 11→Fin (n+2)} {fuel : ℕ} {ps : List ℕ}
    (ok : check slot fuel ps=true) (bad : Pending.excludes n fuel ps)
    (p : CFinal l z β η) (c : z 6=0)
    (x : ℕ→K) (e : Ninth.chartVal (n:=n) x ∘ slot=coords l z β η) : False := by
  let _ : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply bad x
  intro u hu
  have a := List.mem_map_of_mem (f:=fun v=>Ninth.scaledArchive (unpackSPoly fuel v)) hu
  rw [←ok.2] at a
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp a
  apply Balanced.packed_archive_zero slot (matrix i) _ _ (List.all_eq_true.mp ok.1 i hi) eq
  rw [e,matrix_zero p c]

#print axioms rowList
#print axioms check
#print axioms reject

set_option maxHeartbeats 95000000 in
theorem no_ccz0b (B : Pending.Boundary) (p : CFinal 1 z β η) (c : z 6=0)
    (w : z 7=0) (b : z 8=1) : False := by
  let x : ℕ→K := fun j=>match j with
    | 0 => z 0
    | 1 => z 2
    | 2 => β
    | 3 => z 3
    | 4 => η
    | 5 => z 9
    | _ => 0
  refine reject (n:=6) (slot:=![2,4,3,5,6,0,1,0,1,7,0]) (fuel:=382) (ps:=Pending.orig194)
    (compare_individually (n:=6) (p:=rowList) (slot:=![2,4,3,5,6,0,1,0,1,7,0]) (f:=382) (z:=Pending.orig194) matrix (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)) B.e194 p c x ?_
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact w.symm
  · exact b.symm
  · rfl
  · rfl

#print axioms no_ccz0b

set_option maxHeartbeats 95000000 in
theorem no_ccz0w (B : Pending.Boundary) (p : CFinal 1 z β η) (c : z 6=0)
    (w : z 7=1) : False := by
  let x : ℕ→K := fun j=>match j with
    | 0 => z 0
    | 1 => z 2
    | 2 => β
    | 3 => z 3
    | 4 => η
    | 5 => z 8
    | 6 => z 9
    | _ => 0
  refine reject (n:=7) (slot:=![2,4,3,5,6,0,1,1,7,8,0]) (fuel:=2502) (ps:=Pending.orig195)
    (compare_individually (n:=7) (p:=rowList) (slot:=![2,4,3,5,6,0,1,1,7,8,0]) (f:=2502) (z:=Pending.orig195) matrix (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)) B.e195 p c x ?_
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact w.symm
  · rfl
  · rfl
  · rfl

#print axioms no_ccz0w

set_option maxHeartbeats 95000000 in
theorem no_ccz1w (p : CFinal 0 z β η) (c : z 6=0)
    (w : z 7=1) (d : z 0=1) : False := by
  let x : ℕ→K := fun j=>match j with
    | 0 => z 2
    | 1 => β
    | 2 => z 3
    | 3 => η
    | 4 => z 8
    | 5 => z 9
    | _ => 0
  refine reject (n:=6) (slot:=![1,3,2,4,5,0,0,1,6,7,0]) (fuel:=83) (ps:=TransferCerts.sys196_reflection_tenth_complete_ccz1w_orig)
    (compare_individually (n:=6) (p:=rowList) (slot:=![1,3,2,4,5,0,0,1,6,7,0]) (f:=83) (z:=TransferCerts.sys196_reflection_tenth_complete_ccz1w_orig) matrix (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)) (Pending.from_unit TransferCerts.sys196_reflection_tenth_complete_ccz1w_unit_ideal) p c x ?_
  funext j
  fin_cases j
  · exact d.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact w.symm
  · rfl
  · rfl
  · rfl

#print axioms no_ccz1w

set_option maxHeartbeats 95000000 in
theorem no_ccz4w (p : CFinal 0 z β η) (c : z 6=0)
    (w : z 7=1) (t : z 3=1) : False := by
  let x : ℕ→K := fun j=>match j with
    | 0 => z 0
    | 1 => z 2
    | 2 => β
    | 3 => η
    | 4 => z 8
    | 5 => z 9
    | _ => 0
  refine reject (n:=6) (slot:=![2,4,3,1,5,0,0,1,6,7,0]) (fuel:=55) (ps:=TransferCerts.sys197_reflection_tenth_complete_ccz4w_orig)
    (compare_individually (n:=6) (p:=rowList) (slot:=![2,4,3,1,5,0,0,1,6,7,0]) (f:=55) (z:=TransferCerts.sys197_reflection_tenth_complete_ccz4w_orig) matrix (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)) (Pending.from_unit TransferCerts.sys197_reflection_tenth_complete_ccz4w_unit_ideal) p c x ?_
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · exact t.symm
  · rfl
  · rfl
  · rfl
  · exact w.symm
  · rfl
  · rfl
  · rfl

#print axioms no_ccz4w

end CodesC
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Pass from an actual c-polar chart to the nine archived residual
equations. In the direct chart d is the original protected ratio. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open MultiplicationBudget.BReflection.Balanced (ground_one ground_zero hasPole)

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {A L : K} {z : Fin 11→K}
    {j : Option (Fin 3)} {o : Fin 4}

def cView (V : Valuation K Γ) (z : Fin 11→K) := ground V ∘ clearVec 1 0 z

theorem cView_six (V : Valuation K Γ) (z : Fin 11→K) : cView V z 6=0 := by
  change ground V (0*z 6)=0
  rw [zero_mul,ground_zero]

theorem Chart.c_prior (p : Chart V A L z 0 j o)
    (m : o=0 ∨ (j=none ∧ o=1)) : CPrior (ground V L) (cView V z) := by
  have w (e : o=0) : cView V z 7≠0 := by
    subst o
    change ground V (z 7)≠0
    rw [show z 7=1 from p.od.one,ground_one]
    exact one_ne_zero
  constructor
  · rcases m with t|⟨_,t⟩
    · exact Or.inl (w t)
    subst o
    right
    change ground V (z 8)≠0
    rw [show z 8=1 from p.od.one,ground_one]
    exact one_ne_zero
  cases j with
  | none =>
    have e : L=1 := p.tp
    left
    refine ⟨by rw [e,ground_one],?_⟩
    let d : V.valuationSubring := ⟨z 0,p.bound 0 (by decide) (by decide)⟩
    have r : (d:K)=z 0/(L*A^2) := by
      rw [e,show A=1 from p.md.one,one_pow,mul_one,div_one]
    have ns := p.tests.discriminant d r 30 (-3)
    change (30*ground V (d:K)-3)^2≠ -231
    rw [ground_lift V d]
    simpa only [Int.cast_neg,Int.cast_ofNat,sub_eq_add_neg] using ns
  | some i =>
    right
    exact ⟨ground_small V p.tp.1,w (m.resolve_right (by simp))⟩

variable [CharP (ResidueField V.valuationSubring) 31]

theorem Chart.c_values (p : Chart V A L z 0 j o)
    (m : o=0 ∨ (j=none ∧ o=1)) (u : hasPole V (z 4)=false) (c : hasPole V (z 6)=true) :
    ∃ β η,CFinal (ground V L) (cView V z) β η := by
  let R := V.valuationSubring
  let y := clearVec 1 0 z
  have hb : V (z 4)≤1 := by simpa [hasPole] using u
  have bc : 1<V (z 6) := of_decide_eq_true c
  have nz : z 6≠0 := (map_ne_zero V).mp (zero_lt_one.trans bc).ne'
  have small : V (z 6)⁻¹<1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (zero_lt_one.trans bc)).mpr bc
  have bd (i : Fin 11) : V (y i)≤1 := by
    fin_cases i
    · exact p.bound 0 (by decide) (by decide)
    · exact p.bound 1 (by decide) (by decide)
    · exact p.bound 2 (by decide) (by decide)
    · exact p.bound 3 (by decide) (by decide)
    · change V (1*z 4)≤1
      rw [one_mul];exact hb
    · exact p.bound 5 (by decide) (by decide)
    · change V (0*z 6)≤1
      rw [zero_mul,map_zero];exact zero_le
    · exact p.bound 7 (by decide) (by decide)
    · exact p.bound 8 (by decide) (by decide)
    · exact p.bound 9 (by decide) (by decide)
    exact p.bound 10 (by decide) (by decide)
  have hl : V L≤1 := by
    cases j with
    | none => rw [show L=1 from p.tp,map_one]
    | some i => exact p.tp.1.le
  let t : Fin 11→R := fun i=>⟨y i,bd i⟩
  let l : R := ⟨L,hl⟩
  let v : R := ⟨(z 6)⁻¹,small.le⟩
  have q : CCleared l v t := by
    refine ⟨fun e=>inv_ne_zero nz (congrArg R.subtype e),?_⟩
    intro i
    apply R.subtype_injective
    rw [map_add,map_mul,constant_map,coefficient_map,map_one,map_zero]
    change (z 6)⁻¹*constantPart 1 L y i+coefficient 1 L y i=0
    have e := p.eq i
    rw [show A=1 from p.md.one,separated] at e
    apply mul_left_cancel₀ nz
    rw [mul_add,←mul_assoc,mul_inv_cancel₀ nz,one_mul,mul_zero]
    exact e
  have atv : residue R v=0 := (ground_lift V v).symm.trans (ground_small V small)
  have ea : residue R l=ground V L := (ground_lift V l).symm
  have et : residue R ∘ t=cView V z := funext fun i=>(ground_lift V (t i)).symm
  rw [←ea,←et]
  exact q.limitC (by rw [ea,et];exact p.c_prior m) atv

theorem Chart.no_0001w (B : Pending.Boundary) (p : Chart V A L z 0 none 0)
    (u : hasPole V (z 4)=false) (c : hasPole V (z 6)=true) : False := by
  obtain ⟨β,η,h⟩ := p.c_values (.inl rfl) u c
  rw [show L=1 from p.tp,ground_one] at h
  exact CodesC.no_ccz0w B h (cView_six _ _) (by
    change ground V (z 7)=1;rw [show z 7=1 from p.od.one,ground_one])

theorem Chart.no_0001b (B : Pending.Boundary) (p : Chart V A L z 0 none 1)
    (u : hasPole V (z 4)=false) (c : hasPole V (z 6)=true) : False := by
  obtain ⟨β,η,h⟩ := p.c_values (.inr ⟨rfl,rfl⟩) u c
  rw [show L=1 from p.tp,ground_one] at h
  exact CodesC.no_ccz0b B h (cView_six _ _) (ground_small V (p.od.prior 0 (by decide))) (by
    change ground V (z 8)=1;rw [show z 8=1 from p.od.one,ground_one])

theorem Chart.no_0101w (p : Chart V A L z 0 (some 0) 0)
    (u : hasPole V (z 4)=false) (c : hasPole V (z 6)=true) : False := by
  obtain ⟨β,η,h⟩ := p.c_values (.inl rfl) u c
  rw [ground_small V p.tp.1] at h
  exact CodesC.no_ccz1w h (cView_six _ _)
    (by change ground V (z 7)=1;rw [show z 7=1 from p.od.one,ground_one])
    (by change ground V (z 0)=1;rw [show z 0=1 from p.tp.2.one,ground_one])

theorem Chart.no_0401w (p : Chart V A L z 0 (some 2) 0)
    (u : hasPole V (z 4)=false) (c : hasPole V (z 6)=true) : False := by
  obtain ⟨β,η,h⟩ := p.c_values (.inl rfl) u c
  rw [ground_small V p.tp.1] at h
  exact CodesC.no_ccz4w h (cView_six _ _)
    (by change ground V (z 7)=1;rw [show z 7=1 from p.od.one,ground_one])
    (by change ground V (z 3)=1;rw [show z 3=1 from p.tp.2.one,ground_one])

#print axioms cView
#print axioms cView_six
#print axioms Chart.c_prior
#print axioms Chart.c_values
#print axioms Chart.no_0001w
#print axioms Chart.no_0001b
#print axioms Chart.no_0101w
#print axioms Chart.no_0401w

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
