import SevenVectorDecode
import SevenGateChain
import SixWPhysicalBridge
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def sevenHvec (h v w:ℝ):Fin 9→ℝ:=![0,0,0,w,0,v,h,0,1]
def sevenTvec (h v w d e b j k:ℝ):Fin 13→ℝ:=![0,0,0,k,0,j,b,w+h*e+v*d,0,v+e,h+d,0,1]
def sevenLow (a b c:ℝ):Fin 5→ℝ:=![0,c,b,0,a]
def sevenUpper (H:Fin 9→ℝ) (a b c d:ℝ):Fin 9→ℝ:=a•H+padSlots (sevenLow b c d)
def sevenOld (H:Fin 9→ℝ) (T:Fin 13→ℝ) (a b c d e f:ℝ):Fin 13→ℝ:=
  a•T+padSlots (sevenUpper H b c d e)+padSlots (![f]:Fin 1→ℝ)

theorem decode_sevenH (Z U:P) (h v w:ℝ):
    decodeSlots Z U (sevenHvec h v w)=H7 Z U h v w:=by
  unfold decodeSlots sevenHvec H7
  norm_num [Fin.sum_univ_succ,slotBasis,smul_eq_C_mul]
  ring
theorem decode_sevenT (Z U:P) (h v w d e b j k:ℝ):
    decodeSlots Z U (sevenTvec h v w d e b j k)=T7 Z U h v w d e b j k:=by
  unfold decodeSlots sevenTvec T7
  norm_num [Fin.sum_univ_succ,slotBasis,smul_eq_C_mul]
  ring
theorem sevenLow_mem (Z U:P) (a b c:ℝ):
    decodeSlots Z U (sevenLow a b c)∈freeSpan Z U:=by
  apply decodeSlots_free
  intro i hi
  fin_cases i <;> simp_all [sevenLow,freeSlot]

theorem sevenUpper_mem (Z U:P) (H:Fin 9→ℝ) (a b c d:ℝ):
    decodeSlots Z U (sevenUpper H a b c d)∈extend (freeSpan Z U) (decodeSlots Z U H):=by
  rw [sevenUpper,decodeSlots_add,decodeSlots_smul,decode_padSlots (by decide:5≤9)]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (extend_new _ _))
    (extend_old (sevenLow_mem _ _ _ _ _))

theorem sevenOld_mem (Z U:P) (H:Fin 9→ℝ) (T:Fin 13→ℝ) (a b c d e f:ℝ):
    decodeSlots Z U (sevenOld H T a b c d e f)∈extend (extend (freeSpan Z U) (decodeSlots Z U H)) (decodeSlots Z U T):=by
  rw [sevenOld,decodeSlots_add,decodeSlots_add,decodeSlots_smul,
    decode_padSlots (by decide:9≤13),decode_padSlots (by decide:1≤13)]
  apply Submodule.add_mem
  · exact Submodule.add_mem _ (Submodule.smul_mem _ _ (extend_new _ _)) (extend_old (sevenUpper_mem _ _ _ _ _ _ _))
  · apply extend_old
    apply extend_old
    apply decodeSlots_free
    intro i hi
    fin_cases i
    simp [freeSlot] at hi

theorem decode_sevenF (Z U:P) (tau rho kap p:ℝ) (M:Fin 13→ℝ) (N R K:Fin 9→ℝ)
    (O:Fin 13→ℝ) (hu:U^2=tau•Z+rho•(1:P)):
    decodeSlots Z U (sevenFvec tau rho kap p M N R K O)=
      sevenA (decodeSlots Z U M) (decodeSlots Z U N) (decodeSlots Z U R) (decodeSlots Z U K) kap+
      p•sevenB (decodeSlots Z U M) (decodeSlots Z U N) (decodeSlots Z U R) (decodeSlots Z U K)+decodeSlots Z U O:=by
  change decodeSlots Z U
      ((fun i:Fin 25=>convCoeff tau rho M M i.val)-
       (fun i:Fin 25=>convCoeff tau rho N N i.val)+
       kap•((fun i:Fin 25=>convCoeff tau rho R R i.val)-(fun i:Fin 25=>convCoeff tau rho K K i.val))+
       p•((fun i:Fin 25=>convCoeff tau rho M R i.val)-(fun i:Fin 25=>convCoeff tau rho N K i.val))+
       (fun i:Fin 25=>zeroPad O i.val))=_
  simp only [decodeSlots_add,decodeSlots_sub,decodeSlots_smul,
    decode_convCoeff Z U tau rho M M (by decide:13+13-1≤25) hu,
    decode_convCoeff Z U tau rho N N (by decide:9+9-1≤25) hu,
    decode_convCoeff Z U tau rho R R (by decide:9+9-1≤25) hu,
    decode_convCoeff Z U tau rho K K (by decide:9+9-1≤25) hu,
    decode_convCoeff Z U tau rho M R (by decide:13+9-1≤25) hu,
    decode_convCoeff Z U tau rho N K (by decide:9+9-1≤25) hu,
    decode_zeroPad Z U O (by decide:13≤25),sevenA,sevenB,pow_two]

theorem decode_sevenG (Z U:P) (tau rho:ℝ) (M:Fin 13→ℝ) (N R K:Fin 9→ℝ)
    (O:Fin 13→ℝ) (hu:U^2=tau•Z+rho•(1:P)):
    decodeSlots Z U (sevenGvec tau rho M N R K O)=
      sevenB (decodeSlots Z U M) (decodeSlots Z U N) (decodeSlots Z U R) (decodeSlots Z U K)+decodeSlots Z U O:=by
  change decodeSlots Z U
      ((fun i:Fin 21=>convCoeff tau rho M R i.val)-
       (fun i:Fin 21=>convCoeff tau rho N K i.val)+(fun i:Fin 21=>zeroPad O i.val))=_
  simp only [decodeSlots_add,decodeSlots_sub,
    decode_convCoeff Z U tau rho M R (by decide:13+9-1≤21) hu,
    decode_convCoeff Z U tau rho N K (by decide:9+9-1≤21) hu,
    decode_zeroPad Z U O (by decide:13≤21),sevenB]

def sevenD (x:Fin 37→ℝ):ℝ:= -4*x 0/3
def sevenE (x:Fin 37→ℝ) (a:ℝ):ℝ:=(a-4*x 4)/3
def sevenW (x:Fin 37→ℝ) (a xi:ℝ):ℝ:=x 0*(x 4-sevenE x a)+xi/4
def sevenH (x:Fin 37→ℝ) (a xi:ℝ):Fin 9→ℝ:=sevenHvec (x 0) (x 4) (sevenW x a xi)
def sevenT (x:Fin 37→ℝ) (a xi:ℝ):Fin 13→ℝ:=
  sevenTvec (x 0) (x 4) (sevenW x a xi) (sevenD x) (sevenE x a) (x 1) (x 2) (x 3)
def sevenM (x:Fin 37→ℝ) (a xi:ℝ):Fin 13→ℝ:=
  sevenT x a xi+padSlots (sevenUpper (sevenH x a xi) (x 6) (x 7) (x 8) (x 9))
def sevenR (x:Fin 37→ℝ) (a xi:ℝ):Fin 9→ℝ:=
  sevenH x a xi+padSlots (sevenLow (x 10) (x 11) (x 12))
def sevenN (x:Fin 37→ℝ) (a xi:ℝ):Fin 9→ℝ:=
  sevenUpper (sevenH x a xi) (x 13) (x 14) (x 15) (x 16)
def sevenK (x:Fin 37→ℝ) (a xi:ℝ):Fin 9→ℝ:=
  sevenUpper (sevenH x a xi) (x 17) (x 18) (x 19) (x 20)
def sevenO (x:Fin 37→ℝ) (a xi:ℝ):Fin 13→ℝ:=
  sevenOld (sevenH x a xi) (sevenT x a xi) (x 23) (x 24) (x 25) (x 26) (x 27) (x 28)
def sevenP (x:Fin 37→ℝ) (a xi:ℝ):Fin 13→ℝ:=
  sevenOld (sevenH x a xi) (sevenT x a xi) (x 29) (x 30) (x 31) (x 32) (x 33) (x 34)
def sevenF (x:Fin 37→ℝ) (a xi tau rho:ℝ):Fin 25→ℝ:=
  sevenFvec tau rho (x 21) (x 22) (sevenM x a xi) (sevenN x a xi) (sevenR x a xi) (sevenK x a xi) (sevenO x a xi)
def sevenG (x:Fin 37→ℝ) (a xi tau rho:ℝ):Fin 21→ℝ:=
  sevenGvec tau rho (sevenM x a xi) (sevenN x a xi) (sevenR x a xi) (sevenK x a xi) (sevenP x a xi)
def sevenY (x:Fin 37→ℝ) (a xi tau rho:ℝ):Fin 46→ℝ:=
  slotConvolution tau rho (sevenF x a xi tau rho) (sevenG x a xi tau rho)+
    x 35•padSlots (sevenT x a xi)+x 36•padSlots (sevenH x a xi)

theorem sevenY_top (x:Fin 37→ℝ) (a xi tau rho:ℝ):
    sevenY x a xi tau rho 45=0 ∧ sevenY x a xi tau rho 44=1 ∧
    sevenY x a xi tau rho 43=0 ∧ sevenY x a xi tau rho 42=0 ∧
    sevenY x a xi tau rho 41=a ∧ sevenY x a xi tau rho 39=xi:=by
  let F:=sevenF x a xi tau rho
  let G:=sevenG x a xi tau rho
  have hf:=seven_FG_high tau rho (x 21) (x 22) (x 0) (x 4) (sevenW x a xi) (sevenD x) (sevenE x a)
    (sevenM x a xi) (sevenN x a xi) (sevenR x a xi) (sevenK x a xi) (sevenO x a xi) (sevenP x a xi)
    (by norm_num [sevenM,sevenT,sevenTvec,sevenUpper,sevenH,sevenHvec,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
    (by norm_num [sevenM,sevenT,sevenTvec,sevenUpper,sevenH,sevenHvec,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
    (by norm_num [sevenM,sevenT,sevenTvec,sevenUpper,sevenH,sevenHvec,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
    (by norm_num [sevenM,sevenT,sevenTvec,sevenUpper,sevenH,sevenHvec,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
    (by
      change sevenT x a xi 7+(x 6*sevenH x a xi 7+0)=_
      norm_num [sevenT,sevenTvec,sevenH,sevenHvec])
    (by norm_num [sevenR,sevenH,sevenHvec,sevenLow,padSlots,Pi.add_apply])
    (by norm_num [sevenR,sevenH,sevenHvec,sevenLow,padSlots,Pi.add_apply])
    (by norm_num [sevenR,sevenH,sevenHvec,sevenLow,padSlots,Pi.add_apply])
    (by norm_num [sevenR,sevenH,sevenHvec,sevenLow,padSlots,Pi.add_apply])
    (by norm_num [sevenR,sevenH,sevenHvec,sevenLow,padSlots,Pi.add_apply])
    (by norm_num [sevenN,sevenUpper,sevenH,sevenHvec,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
    (by norm_num [sevenK,sevenUpper,sevenH,sevenHvec,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul])
  change F 24=1 ∧ F 23=0 ∧ F 22=2*(x 0+sevenD x) ∧ F 21=2*(x 4+sevenE x a) ∧
    F 19=2*(sevenW x a xi+x 0*sevenE x a+x 4*sevenD x)+2*(x 0+sevenD x)*(x 4+sevenE x a) ∧
    G 20=1 ∧ G 19=0 ∧ G 18=2*x 0+sevenD x ∧ G 17=2*x 4+sevenE x a ∧
    G 15=(sevenW x a xi+x 0*sevenE x a+x 4*sevenD x)+sevenW x a xi+(x 0+sevenD x)*x 4+(x 4+sevenE x a)*x 0 at hf
  rcases hf with ⟨a24,a23,a22,a21,a19,b20,b19,b18,b17,b15⟩
  obtain ⟨h44,h43,h42,h41,h39⟩:=seven_high_pivots tau rho (x 0) (x 4) (sevenD x) (sevenE x a)
    (sevenW x a xi) xi a F G (by unfold sevenD; ring) (by rfl) (by rfl)
    a24 a23 a22 a21 a19 b20 b19 b18 b17 b15
  have h45:=slotConvolution_above tau rho F G (45:Fin 46) (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals simp [sevenY,padSlots,Pi.add_apply,Pi.smul_apply,smul_eq_mul,show sevenF x a xi tau rho=F from rfl,show sevenG x a xi tau rho=G from rfl,h45,h44,h43,h42,h41,h39]

/-- The literal list in seven_cone.py: descending slots 40..3,
excluding 39 and 4. We do not require any free readout entries. -/
def sevenActive (i : ℕ) : Prop := (3 ≤ i) ∧ (i ≤ 40) ∧ (i ≠ 4) ∧ (i ≠ 39)

theorem seven_original_residual_physical (T c u tau rho a xi:ℝ) (x:Fin 37→ℝ)
    (target:Fin 45→ℝ)
    (hu:(C u*X:P)^2=tau•evenGenerator T c+rho•(1:P))
    (hg:g7 (x 0) (x 4) (sevenW x a xi) (sevenD x) (sevenE x a)≠0) (hk:0<x 21)
    (htop:target 44=1 ∧ target 43=0 ∧ target 42=0 ∧ target 41=a ∧ target 39=xi)
    (heq:∀ i:Fin 45,sevenActive i.val→sevenY x a xi tau rho ⟨i.val,by omega⟩=target i):
    Computes (inputs ℝ) 7 (decodeSlots (evenGenerator T c) (C u*X) target):=by
  let Z:=evenGenerator T c
  let U:P:=C u*X
  let H:=sevenH x a xi
  let TT:=sevenT x a xi
  let V:=extend (extend (freeSpan Z U) (decodeSlots Z U H)) (decodeSlots Z U TT)
  have hH:decodeSlots Z U H=H7 Z U (x 0) (x 4) (sevenW x a xi):=decode_sevenH _ _ _ _ _
  have hT:decodeSlots Z U TT=T7 Z U (x 0) (x 4) (sevenW x a xi) (sevenD x) (sevenE x a) (x 1) (x 2) (x 3):=decode_sevenT _ _ _ _ _ _ _ _ _ _
  have hM:decodeSlots Z U (sevenM x a xi)∈V:=by
    rw [sevenM,decodeSlots_add,decode_padSlots (by decide:9≤13)]
    exact Submodule.add_mem _ (extend_new _ _) (extend_old (sevenUpper_mem _ _ _ _ _ _ _))
  have hR:decodeSlots Z U (sevenR x a xi)∈V:=by
    rw [sevenR,decodeSlots_add,decode_padSlots (by decide:5≤9)]
    exact extend_old (Submodule.add_mem _ (extend_new _ _) (extend_old (sevenLow_mem _ _ _ _ _)))
  have hN:decodeSlots Z U (sevenN x a xi)∈V:=extend_old (sevenUpper_mem _ _ _ _ _ _ _)
  have hK:decodeSlots Z U (sevenK x a xi)∈V:=extend_old (sevenUpper_mem _ _ _ _ _ _ _)
  have hO:decodeSlots Z U (sevenO x a xi)∈V:=sevenOld_mem _ _ _ _ _ _ _ _ _ _
  have hP:decodeSlots Z U (sevenP x a xi)∈V:=sevenOld_mem _ _ _ _ _ _ _ _ _ _
  let E:=padSlots (m:=46) target-sevenY x a xi tau rho
  have htopY:=sevenY_top x a xi tau rho
  have hE:decodeSlots Z U E∈freeSpan Z U:=by
    apply decodeSlots_free
    intro i hi
    by_cases hactive:sevenActive i.val
    · have hil:i.val<45:=by unfold sevenActive at hactive; omega
      simp only [E,Pi.sub_apply,padSlots,dite_eq_left hil]
      rw [heq ⟨i.val,hil⟩ hactive]
      exact sub_self _
    · have hc:i.val=45∨i.val=44∨i.val=43∨i.val=42∨i.val=41∨i.val=39:=by
        have hil:=i.isLt
        unfold freeSlot at hi
        unfold sevenActive at hactive
        omega
      rcases hc with h|h|h|h|h|h
      · have hi':i=(45:Fin 46):=Fin.ext h
        rw [hi']
        simp [E,padSlots,htopY]
      · have hi':i=(44:Fin 46):=Fin.ext h
        rw [hi']
        simp [E,padSlots,htopY,htop]
      · have hi':i=(43:Fin 46):=Fin.ext h
        rw [hi']
        simp [E,padSlots,htopY,htop]
      · have hi':i=(42:Fin 46):=Fin.ext h
        rw [hi']
        simp [E,padSlots,htopY,htop]
      · have hi':i=(41:Fin 46):=Fin.ext h
        rw [hi']
        simp [E,padSlots,htopY,htop]
      · have hi':i=(39:Fin 46):=Fin.ext h
        rw [hi']
        simp [E,padSlots,htopY,htop]
  have hY:decodeSlots Z U (sevenY x a xi tau rho)=
      decodeSlots Z U (sevenF x a xi tau rho)*decodeSlots Z U (sevenG x a xi tau rho)+
        x 35•decodeSlots Z U TT+x 36•decodeSlots Z U H:=by
    rw [sevenY,decodeSlots_add,decodeSlots_add,decodeSlots_smul,decodeSlots_smul,
      decode_convolution Z U tau rho _ _ hu,decode_padSlots (by decide:13≤46),decode_padSlots (by decide:9≤46)]
  let outcor:=x 35•decodeSlots Z U TT+x 36•decodeSlots Z U H+decodeSlots Z U E
  have hout:outcor∈V:=Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (extend_new _ _)) (Submodule.smul_mem _ _ (extend_old (extend_new _ _))))
      (extend_old (extend_old hE))
  have htarget:decodeSlots Z U target=decodeSlots Z U (sevenF x a xi tau rho)*decodeSlots Z U (sevenG x a xi tau rho)+outcor:=by
    have hdiff:decodeSlots Z U E=decodeSlots Z U target-decodeSlots Z U (sevenY x a xi tau rho):=by
      change decodeSlots Z U (padSlots (m:=46) target-sevenY x a xi tau rho)=_
      rw [decodeSlots_sub,decode_padSlots (by decide:45≤46)]
    dsimp only [outcor]
    rw [hdiff,hY]
    abel
  have hmem:=And.intro hM (And.intro hN (And.intro hR (And.intro hK (And.intro hO (And.intro hP hout)))))
  have hV:V=extend (extend (freeSpan Z U) (H7 Z U (x 0) (x 4) (sevenW x a xi)))
      (T7 Z U (x 0) (x 4) (sevenW x a xi) (sevenD x) (sevenE x a) (x 1) (x 2) (x 3)):=by
    change extend (extend (freeSpan Z U) (decodeSlots Z U H)) (decodeSlots Z U TT)=_
    rw [hH,hT]
  rw [hV] at hmem
  apply seven_physical_recovery T c u tau rho (x 0) (x 4) (sevenW x a xi)
    (sevenD x) (sevenE x a) (x 1) (x 2) (x 3) (x 21) (x 22)
    (decodeSlots Z U (sevenM x a xi)) (decodeSlots Z U (sevenN x a xi))
    (decodeSlots Z U (sevenR x a xi)) (decodeSlots Z U (sevenK x a xi))
    (decodeSlots Z U (sevenO x a xi)) (decodeSlots Z U (sevenP x a xi)) outcor _
    hu hg hk hmem
  rw [htarget,sevenF,sevenG,decode_sevenF Z U tau rho _ _ _ _ _ _ _ hu,
    decode_sevenG Z U tau rho _ _ _ _ _ hu]

#print axioms seven_original_residual_physical
end
end ChapterSixVolume
