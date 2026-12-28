module

public import Ch6Upper.Plane56Circuit

/-! Dual evaluation over dyadic polynomial enclosures. All columns refer
    to derivatives of the original real coefficient map. -/
@[expose] public section
namespace Ch6Upper.Plane56
open Polynomial Ch6Upper.Dyadic224 Ch6Upper.Eight55
set_option maxRecDepth 20000
set_option maxHeartbeats 3500000

structure Jet where
  value : List B224
  slope : List B224
  deriving DecidableEq

def prodFast (a b : List B224) := if b.isEmpty then pMul b a else pMul a b

def liftBall (t : B224) := pScale t (pPower 0)

def jetOps (zs : List B224) (k : ℕ) : Ops Jet where
  zero := ⟨[],[]⟩
  x n := ⟨pPower n,[]⟩
  z i := ⟨liftBall (zs.getD i.val bZero),liftBall (if i.val == k then bOne else bZero)⟩
  add a b := ⟨pAdd a.value b.value,pAdd a.slope b.slope⟩
  sub a b := ⟨pSub a.value b.value,pSub a.slope b.slope⟩
  mul a b := ⟨prodFast a.value b.value,
    pAdd (prodFast a.slope b.value) (prodFast a.value b.slope)⟩

def Sound (z : VecN 55) (k : Fin 55) (f : VecN 55 → ℝ[X]) (a : Jet) : Prop :=
  PolyMem (f z) a.value ∧ ∃ df, PolyDiffAt 55 f z df ∧ PolyMem (df k) a.slope

theorem prodFast_sound {P Q : ℝ[X]} {a b : List B224}
    (ha : PolyMem P a) (hb : PolyMem Q b) : PolyMem (P * Q) (prodFast a b) := by
  unfold prodFast
  split
  · rw [mul_comm]
    exact polyMem_mul hb ha
  · exact polyMem_mul ha hb

theorem liftBall_sound {x : ℝ} {s : B224} (hx : s.Mem x) :
    PolyMem (C x) (liftBall s) := by
  simpa only [pow_zero,mul_one,liftBall] using polyMem_scale hx (polyMem_power 0)

theorem jet_simulation {z : VecN 55} {zs : List B224}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i)) (k : Fin 55) :
    Sim analyticOps (jetOps zs k.val) (Sound z k) where
  zero := ⟨polyMem_zero,_,polyDiffAt_const _ _,polyMem_zero⟩
  x n := ⟨polyMem_power n,_,polyDiffAt_const _ _,polyMem_zero⟩
  z i := by
    have bit : (if i.val == k.val then bOne else bZero).Mem
        (if k = i then 1 else 0) := by
      by_cases h : k = i
      · subst h
        simp [bOne_mem]
      · have he : (i.val == k.val) = false := by
          simp [beq_eq_false_iff_ne]
          exact fun e => h (Fin.ext e.symm)
        simp [he,h,bZero_mem]
    exact ⟨liftBall_sound (hzs i),_,polyDiffAt_coord_C i z,liftBall_sound bit⟩
  add := by
    rintro a a' b b' ⟨ha,da,hd,hd'⟩ ⟨hb,db,he,he'⟩
    exact ⟨polyMem_add ha hb,_,polyDiffAt_add hd he,polyMem_add hd' he'⟩
  sub := by
    rintro a a' b b' ⟨ha,da,hd,hd'⟩ ⟨hb,db,he,he'⟩
    exact ⟨polyMem_sub ha hb,_,polyDiffAt_sub hd he,polyMem_sub hd' he'⟩
  mul := by
    rintro a a' b b' ⟨ha,da,hd,hd'⟩ ⟨hb,db,he,he'⟩
    exact ⟨prodFast_sound ha hb,_,polyDiffAt_mul hd he,
      polyMem_add (prodFast_sound hd' hb) (prodFast_sound ha he')⟩

theorem jet_sound {z : VecN 55} {zs : List B224}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i)) (k : Fin 55) :
    Sound z k output (circuit (jetOps zs k.val)) := by
  have hs := circuit_sim (jet_simulation hzs k)
  rw [chart_formula] at hs
  exact hs

def residual (zs : List B224) : List B224 :=
  pSub (circuit (jetOps zs 0)).value (pPower 3)

def column (zs : List B224) (k : ℕ) : List B224 :=
  (List.range 55).map (pGet (circuit (jetOps zs k)).slope)

theorem residual_sound {z : VecN 55} {zs : List B224}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i)) (i : Fin 55) :
    (pGet (residual zs) i.val).Mem (chart z i - if i.val = 3 then 1 else 0) := by
  have h := polyMem_sub (jet_sound hzs 0).1 (polyMem_power 3) i.val
  simpa only [residual,chart,coeff_sub,coeff_X_pow,Fin.val_zero] using h

theorem column_sound {z : VecN 55} {zs : List B224}
    (hzs : ∀ i : Fin 55, (zs.getD i.val bZero).Mem (z i)) (k p : Fin 55) :
    ((column zs k.val).getD p.val bZero).Mem
      (fderiv ℝ chart z (Pi.single k 1) p) := by
  obtain ⟨_,d,h,hb⟩ := jet_sound hzs k
  have link := fderiv_single_of_polyDiffAt h (fun i : Fin 55 => i.val) (fun _ => 0) k p
  have eq : (fun w (i : Fin 55) => (output w).coeff i.val - 0) = chart := by
    funext w i
    simp [chart]
  rw [eq] at link
  rw [link]
  unfold column
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range p.isLt]
  exact hb p.val

#print axioms jet_sound
#print axioms residual_sound
#print axioms column_sound
end Ch6Upper.Plane56
