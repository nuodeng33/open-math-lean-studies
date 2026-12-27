import FirstPeakOcticForceTable
import FirstPeakTransport
import FirstPeakLayerPull
import Mathlib.RingTheory.Ideal.Quotient.Operations
import FirstPeakSixJet

/-! The two errors in the octic seventh coefficient are divisible by the fourth power of the auxiliary scale over any rational algebra. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000
open FiniteLayer
variable {R S : Type} [CommRing R] [CommRing S] [Algebra ℚ R] [Algebra ℚ S] (x : ℕ → R)
def data : RowInput R :=
  ⟨a.read x,b.read x,d.read x,f.read x,g.read x,0,0,0,0,0,0⟩
def labels (i : Fin 31) := (y i.val).read x
def sample := trial (NormalB.target (labels x)) (data x) (p.read x)
def error (mode : Bool) :=
  if mode then (sample x).J-leadJ.read x else
    (pOf (sample x).Y (sample x).T).coeff 7-leadP.read x

variable [Nontrivial R]
theorem natural (φ : R →ₐ[ℚ] S) (mode : Bool) :
    φ (error x mode)=error (φ ∘ x) mode := by
  let f := φ.toRingHom
  let D := sample x
  have hy : Centered D.Y 32 := NormalB.target_top _
  have ht : Centered D.T 12 := prefix_top _ _ _
  have y0 : φ.toRingHom ∘ labels x=labels (φ ∘ x) := funext fun _ => expr_map φ x _
  have w0 : mapInput φ (data x)=data (φ ∘ x) := by
    simp only [mapInput,data,expr_map,map_zero]
  have e : sample (φ ∘ x)=D.transport f := by
    have m := trial_map φ (NormalB.target_top (labels x)) (data x) (p.read x)
    rw [w0,expr_map,NormalB.target_map,y0] at m
    exact m.symm
  have j0 : (D.transport f).J=φ D.J := by
    change _=f D.J
    simp only [Division.J,Division.k,Division.l,Division.l' f hy ht,Division.w f hy ht,
      coeff_map,map_sub,map_mul]
    rfl
  have p0 : pOf (D.transport f).Y (D.transport f).T=(pOf D.Y D.T).map f :=
    (actual_p_map f ht).symm
  rw [error,error,e,j0,p0,coeff_map]
  cases mode <;> simp only [Bool.false_eq_true,ite_false,ite_true,map_sub,expr_map] <;> rfl

variable (hx : x 0^(3+1)=0)
section
include hx
theorem label_target : poly x Y=NormalB.target (labels x) := by
  rw [←NormalB.centered_series (centered x (by decide) topY)]
  apply congrArg NormalB.target
  funext i
  change (poly x Y).coeff i.val=_
  rw [←slot_read,labels]
  exact Expr.eq_of_agrees x hx (List.all_eq_true.mp labels_ok i.val (List.mem_range.mpr i.isLt))

theorem v_eq : vOf (poly x Y) (poly x T)=poly x V := by
  rw [vOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).1]

theorem w_eq : wOf (poly x Y) (poly x T)=poly x W := by
  rw [wOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).1]

theorem readL (j : ℕ) : (L j).read x=(lOf (poly x Y) (poly x T)).coeff j := by
  rw [lOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).2]
  exact value_diff x hx _ okV okW j

theorem readP (j : ℕ) : (P j).read x=(pOf (poly x Y) (poly x T)).coeff j := by
  rw [pOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).2]
  exact value_diff x hx _ okT okV j

theorem prefix_eq : prefixT (poly x Y) (data x) (p.read x)=poly x T := by
  have z (q : Expr) (u : Expr.agrees 3 q nul=true) : q.read x=0 := Expr.eq_of_agrees x hx u
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 3 (slot T 10) a=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 3 (slot T 9) b=true)
  · rw [←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 3 (slot T 8) d=true)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 3 (L 6) f=true)
  · rw [←readL x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 3 (L 5) g=true)
  · rw [←readP x hx]
    exact Expr.eq_of_agrees x hx (by decide +kernel : Expr.agrees 3 (P 11) p=true)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,v_eq x hx,←slot_read]
    exact Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 3 (P 9) (slot V 6*p)=true)


theorem vanish (mode : Bool) : error x mode=0 := by
  have j : J.read x=(sample x).J := by
    rw [sample,←label_target x hx,trial,prefix_eq x hx]
    simp only [J,Expr.read_sub,Expr.read_mul,readL x hx,slot_read,←w_eq x hx]
    rfl
  have q : (P 7).read x=(pOf (sample x).Y (sample x).T).coeff 7 := by
    rw [sample,←label_target x hx,trial,prefix_eq x hx]
    exact readP x hx 7
  rw [error,←j,←q]
  split
  · exact sub_eq_zero.mpr (Expr.eq_of_agrees x hx j_ok)
  exact sub_eq_zero.mpr (Expr.eq_of_agrees x hx p_ok)
end

theorem precision (mode : Bool) : x 0^4 ∣ error x mode := by
  let I : Ideal R := Ideal.span {x 0^4}
  let φ : R →ₐ[ℚ] R ⧸ I := Ideal.Quotient.mkₐ ℚ I
  have ker (r : R) : φ r=0 ↔ x 0^4 ∣ r := Ideal.Quotient.eq_zero_iff_dvd _ _
  apply (ker _).mp
  by_cases h : Nontrivial (R ⧸ I)
  · let _ := h
    rw [natural]
    apply vanish
    change φ (x 0)^(3+1)=0
    rw [←map_pow]
    exact (ker _).mpr dvd_rfl
  let _ := not_nontrivial_iff_subsingleton.mp h
  exact Subsingleton.elim _ _

#print axioms natural
#print axioms vanish
#print axioms precision
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force

/-! Extra divisibility by the odd amplitude. Vanishing at zero is proved by physical dilation and is applied after lifting the fourth-order divisibility to the polynomial ring. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet Dilation
noncomputable section
set_option maxHeartbeats 13000000
set_option maxRecDepth 66000

open Tail
variable {K : Type} [Field K] [CharZero K]

theorem index_read (v : ℕ → K) (i j : ℕ) (hi : i<42) (hj : j<64) :
    (sym i j).read v=v 0^j*v (i+1) := value_atom v hi hj

theorem eta_read (v : ℕ → K) : eta.read v=v 5 := by
  rw [eta,index_read _ _ _ (by decide) (by decide),pow_zero,one_mul]

theorem label_formula (v : ℕ → K) (i : Fin 31) :
    labels v i=(if i.val%2=0 then 1 else v 5)*v 0^((32-i.val)/2)*v (i.val+6) := by
  rw [labels,y]
  have d : 5+i.val+1=i.val+6 := by omega
  split
  · rw [index_read _ _ _ (by omega) (by omega),d,one_mul]
  rw [Expr.read_mul,eta_read,index_read _ _ _ (by omega) (by omega),d,mul_assoc]

theorem sign_zero (v : ℕ → K) (hv : v 5=0) (mode : Bool) : error v mode=0 := by
  let z := NormalB.target (labels v)
  let w := data v
  let D := sample v
  have n : (-1:K)≠0 := neg_ne_zero.mpr one_ne_zero
  have h : Dilation.Good D := ⟨NormalB.target_top _,prefix_top _ _ _⟩
  have ey : scale (-1) 32 z=z := by
    unfold z
    have h0 := Dilation.centered n (NormalB.target_top (labels v)) (by decide)
    rw [←NormalB.centered_series h0]
    apply congrArg NormalB.target
    funext i
    rw [OrderedB.values,exact_slot n 32 i.val (by omega),NormalB.target,coeff_add,coeff_X_pow,
      NormalB.series_get,ite_eq_right (by omega),zero_add,label_formula]
    by_cases hi : i.val%2=0
    · rw [(show Even (32-i.val) by rw [Nat.even_iff];omega).neg_one_pow,one_mul]
    rw [ite_eq_right hi,hv,zero_mul,zero_mul,mul_zero]
  have y' : (y 29).read v=0 := by
    change labels v 29=0
    rw [label_formula,ite_eq_right (by decide),hv,zero_mul,zero_mul]
  have g' : g.read v=0 := by rw [g,Expr.read_mul,eta_read,hv,zero_mul]
  have b' : bo.read v=0 := by rw [bo,Expr.read_mul,eta_read,hv,zero_mul]
  have l : leading.read v=0 := by
    have y2 : (y 27).read v=0 := by
      change labels v 27=0
      rw [label_formula,ite_eq_right (by decide),hv,zero_mul,zero_mul]
    simp only [leading,Expr.read_sub,Expr.read_mul,Expr.read_add,b',y2,y',zero_mul,mul_zero,
      add_zero,sub_zero]
  have c : cubic.read v=0 := by
    simp only [cubic,Expr.read_mul,Expr.read_add,b',y',mul_zero,add_zero]
  have z1 : leadJ.read v=0 := by rw [leadJ,Expr.read_sub,c,l,sub_zero]
  have z2 : leadP.read v=0 := by
    simp only [leadP,Expr.read_add,Expr.read_sub,Expr.read_mul,c,l,g',mul_zero,
      add_zero,sub_zero]
  have eb : w.b=0 := by
    change b.read v=0
    rw [b,Expr.read_add,Expr.read_mul,b',y',mul_zero,add_zero]
  have same : scaledInputs (-1) w=w := by
    have eg : w.g=0 := g'
    change scaledInputs (-1) w=⟨w.a,w.b,w.d,w.f,w.g,0,0,0,0,0,0⟩
    norm_num [scaledInputs,eb,eg,show w.t=0 from rfl,show w.c=0 from rfl,
      show w.s=0 from rfl,show w.r=0 from rfl]
  have et : scale (-1) 12 D.T=D.T := by
    have k := section_prefix n (show Centered z 32 from h.y) w 0
    rw [ey,same,mul_zero] at k
    exact k.symm
  have ed : stretch (-1) D=D := by
    change (⟨scale (-1) 32 z,scale (-1) 12 D.T,(-1)^6*w.f,(-1)^7*w.g,(-1)^8*0,
      (-1)^12*0,(-1)^10*0,(-1)^11*0,(-1)^9*0⟩ : Division K)=
      ⟨z,D.T,w.f,w.g,0,0,0,0,0⟩
    norm_num [ey,et,show w.g=0 from g']
  have j := J_scale n h
  have p' := N_scale n h
  rw [ed] at j p'
  have jp : D.J=0 := by norm_num at j;linear_combination j/2
  have np : D.N=0 := by norm_num at p';linear_combination p'/2
  rw [Division.N,show D.P=0 from rfl,mul_zero,zero_sub,neg_eq_zero] at np
  rw [error,z1,z2,sub_zero,sub_zero]
  split
  · exact jp
  exact np

def parameterize {R : Type} [CommRing R] (x : ℕ → R) (i : ℕ) : R[X] :=
  if i=5 then X else C (x i)

variable {A : ValuationSubring K} [Algebra ℚ A]

theorem double_factor (x : ℕ → A) (hn : x 0≠0) (m : Bool) :
    x 0^4*x 5 ∣ error x m := by
  let y := parameterize x
  let F := error y m
  obtain ⟨q,hq⟩ := precision y m
  change F=C (x 0)^4*q at hq
  have at_t (t : A) :
      F.eval t=error (fun i => if i=5 then t else x i) m := by
    let φ := rat (evalRingHom t)
    have e : φ ∘ y=fun i => if i=5 then t else x i := by
      funext i
      change (parameterize x i).eval t=_
      by_cases h : i=5 <;> simp [parameterize,h]
    exact (natural y φ m).trans (congrArg (fun v => error v m) e)
  have hzero : F.eval 0=0 := by
    apply A.subtype_injective
    rw [at_t,map_zero]
    change rat A.subtype (error _ m)=0
    rw [natural]
    apply sign_zero
    simp only [Function.comp_apply,ite_true,map_zero]
  rw [hq,eval_mul,eval_pow,eval_C] at hzero
  obtain ⟨b,hb⟩ := (dvd_iff_isRoot (a:=0) (p:=q)).mpr
    ((mul_eq_zero.mp hzero).resolve_left (pow_ne_zero 4 hn))
  rw [map_zero,sub_zero] at hb
  have e := at_t (x 5)
  rw [hq,hb,eval_mul,eval_pow,eval_C,eval_mul,eval_X,
    show (fun i => if i=5 then x 5 else x i)=x by funext i;by_cases eq : i=5 <;> simp [eq]] at e
  exact ⟨b.eval (x 5),e.symm.trans (mul_assoc _ _ _).symm⟩

#print axioms sign_zero
#print axioms double_factor
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Force
