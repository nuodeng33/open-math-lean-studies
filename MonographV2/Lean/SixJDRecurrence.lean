import SixJDHigh
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

theorem slotConvolution_pad_left_high (tau kap p:ℝ) (H:Fin 9→ℝ) (D:Fin 9→ℝ)
    (k:Fin 22) (hk:16<k.val) :
    slotConvolution tau kap (p•padSlots (m:=13) H) D k=0 := by
  unfold slotConvolution
  apply Finset.sum_eq_zero; intro i _
  apply Finset.sum_eq_zero; intro j _
  by_cases hi:i.val<9
  · exact slotPairCoeff_zeroAbove _ _ _ _ _ _ _ (by omega)
  · simp [padSlots,hi,slotPairCoeff]

theorem slotConvolution_pad_left_16 (tau kap p:ℝ) (H:Fin 9→ℝ) (D:Fin 9→ℝ)
    (hh:H 8=1) (hd:D 8=1) :
    slotConvolution tau kap (p•padSlots (m:=13) H) D (16:Fin 22)=p := by
  unfold slotConvolution
  norm_num [slotPairCoeff,Fin.sum_univ_succ,padSlots,hh,hd]

theorem slotConvolution_update_right_above (tau kap:ℝ)
    (J:Fin 13→ℝ) (D:Fin 9→ℝ) (j:Fin 9) (r:ℝ) (k:Fin 22) (hk:j.val+13≤k.val) :
    slotConvolution tau kap J (Function.update D j r) k=slotConvolution tau kap J D k := by
  rw [slotConvolution_comm tau kap J (Function.update D j r) k,
      slotConvolution_comm tau kap J D k]
  exact slotConvolution_update_left_above tau kap D J j r ⟨k.val,by omega⟩ hk

theorem slotConvolution_update_right_pivot (tau kap:ℝ)
    (J:Fin 13→ℝ) (D:Fin 9→ℝ) (j:Fin 9) (r:ℝ) (hj:J 12=1) :
    slotConvolution tau kap J (Function.update D j r) ⟨j.val+12,by omega⟩=
      slotConvolution tau kap J D ⟨j.val+12,by omega⟩+r-D j := by
  rw [slotConvolution_comm tau kap J (Function.update D j r) _,
      slotConvolution_comm tau kap J D _]
  rw [slotConvolution_update_left_topEven tau kap D J j r (12:Fin 13) _ (by decide) (by decide) (by rfl),hj]
  ring

structure SixJDRecord where
  J : Fin 13→ℝ
  D : Fin 9→ℝ
  w : ℝ
  wh : ℝ

def sixJD (tau kap:ℝ) (F:Fin 21→ℝ) (T:Fin 13→ℝ) (H:Fin 9→ℝ) (L:Fin 5→ℝ) (q s:ℝ):SixJDRecord :=
  let J0:=T+q•padSlots (m:=13) L
  let D0:=H+s•padSlots (m:=9) L
  let p:=F 16-slotConvolution tau kap J0 D0 16
  let J1:=J0+p•padSlots (m:=13) H
  let D1:=Function.update D0 (2:Fin 9) (D0 2+F 14-slotConvolution tau kap J1 D0 14)
  let D2:=Function.update D1 (1:Fin 9) (D1 1+F 13-slotConvolution tau kap J1 D1 13)
  let w:=F 12-slotConvolution tau kap J1 D2 12
  let J2:=Function.update J1 (2:Fin 13) (J1 2+F 10-slotConvolution tau kap J1 D2 10-w*T 10)
  let J3:=Function.update J2 (1:Fin 13) (J2 1+F 9-slotConvolution tau kap J2 D2 9-w*T 9)
  let wh:=F 8-slotConvolution tau kap J3 D2 8-w*T 8
  ⟨J3,D2,w,wh⟩

/-- The actual seven eliminated JD pivots are discharged algebraically.
No residual zero hypotheses except the original monic highest slots.
The five surviving low equations are still tested at the root. -/
theorem sixJD_pivots (tau kap:ℝ) (F:Fin 21→ℝ) (T:Fin 13→ℝ) (H:Fin 9→ℝ) (L:Fin 5→ℝ) (q s:ℝ)
    (ht:T 12=1) (hh:H 8=1) :
    let R:=sixJD tau kap F T H L q s
    ∀ k:Fin 22,k.val=16∨k.val=14∨k.val=13∨k.val=12∨k.val=10∨k.val=9∨k.val=8 →
      padSlots F k-slotConvolution tau kap R.J R.D k=R.w*padSlots T k+R.wh*padSlots H k := by
  dsimp only [sixJD]
  let J0:=T+q•padSlots (m:=13) L
  let D0:=H+s•padSlots (m:=9) L
  let p:=F 16-slotConvolution tau kap J0 D0 16
  let J1:=J0+p•padSlots (m:=13) H
  let D1:=Function.update D0 (2:Fin 9) (D0 2+F 14-slotConvolution tau kap J1 D0 14)
  let D2:=Function.update D1 (1:Fin 9) (D1 1+F 13-slotConvolution tau kap J1 D1 13)
  let w:=F 12-slotConvolution tau kap J1 D2 12
  let J2:=Function.update J1 (2:Fin 13) (J1 2+F 10-slotConvolution tau kap J1 D2 10-w*T 10)
  let J3:=Function.update J2 (1:Fin 13) (J2 1+F 9-slotConvolution tau kap J2 D2 9-w*T 9)
  let wh:=F 8-slotConvolution tau kap J3 D2 8-w*T 8
  change ∀ k:Fin 22,_→padSlots F k-slotConvolution tau kap J3 D2 k=w*padSlots T k+wh*padSlots H k
  have hJ:J1 12=1:=by simp [J1,J0,padSlots,ht]
  have hD:D0 8=1:=by simp [D0,padSlots,hh]
  have hD2:D2 8=1:=by
    simp [D2,D1,Function.update_of_ne,show (8:Fin 9)≠1 by decide,show (8:Fin 9)≠2 by decide,hD]
  have h16:slotConvolution tau kap J1 D0 16=F 16:=by
    unfold J1
    rw [slotConvolution_add_left]
    simp only [Pi.add_apply]
    rw [slotConvolution_pad_left_16 tau kap p H D0 hh hD]
    dsimp [p]; ring
  have h14:slotConvolution tau kap J1 D1 14=F 14:=by
    calc
      _ = slotConvolution tau kap J1 D0 14+(D0 2+F 14-slotConvolution tau kap J1 D0 14)-D0 2 := by
        exact slotConvolution_update_right_pivot tau kap J1 D0 (2:Fin 9) _ hJ
      _ = _ := by ring
  have h13:slotConvolution tau kap J1 D2 13=F 13:=by
    calc
      _ = slotConvolution tau kap J1 D1 13+(D1 1+F 13-slotConvolution tau kap J1 D1 13)-D1 1 := by
        exact slotConvolution_update_right_pivot tau kap J1 D1 (1:Fin 9) _ hJ
      _ = _ := by ring
  have hd1:(∀ k:Fin 22,14<k.val→slotConvolution tau kap J1 D1 k=slotConvolution tau kap J1 D0 k):=by
    intro k hk; unfold D1; exact slotConvolution_update_right_above tau kap J1 D0 (2:Fin 9) _ k (by omega)
  have hd2:(∀ k:Fin 22,13<k.val→slotConvolution tau kap J1 D2 k=slotConvolution tau kap J1 D1 k):=by
    intro k hk; unfold D2; exact slotConvolution_update_right_above tau kap J1 D1 (1:Fin 9) _ k (by omega)
  have h10:slotConvolution tau kap J2 D2 10=F 10-w*T 10:=by
    unfold J2
    rw [slotConvolution_update_left_topEven tau kap J1 D2 (2:Fin 13) _ (8:Fin 9) (10:Fin 22) (by decide) (by decide) (by decide),hD2]
    ring
  have h9:slotConvolution tau kap J3 D2 9=F 9-w*T 9:=by
    unfold J3
    rw [slotConvolution_update_left_topEven tau kap J2 D2 (1:Fin 13) _ (8:Fin 9) (9:Fin 22) (by decide) (by decide) (by decide),hD2]
    ring
  have hj2:(∀ k:Fin 22,10<k.val→slotConvolution tau kap J2 D2 k=slotConvolution tau kap J1 D2 k):=by
    intro k hk; unfold J2; exact slotConvolution_update_left_above tau kap J1 D2 (2:Fin 13) _ k (by omega)
  have hj3:(∀ k:Fin 22,9<k.val→slotConvolution tau kap J3 D2 k=slotConvolution tau kap J2 D2 k):=by
    intro k hk; unfold J3; exact slotConvolution_update_left_above tau kap J2 D2 (1:Fin 13) _ k (by omega)
  intro k hk
  rcases hk with h|h|h|h|h|h|h
  · have he:k=16:=Fin.ext h; subst k
    rw [hj3 _ (by decide),hj2 _ (by decide),hd2 _ (by decide),hd1 _ (by decide),h16]
    simp [padSlots]
  · have he:k=14:=Fin.ext h; subst k
    rw [hj3 _ (by decide),hj2 _ (by decide),hd2 _ (by decide),h14]
    simp [padSlots]
  · have he:k=13:=Fin.ext h; subst k
    rw [hj3 _ (by decide),hj2 _ (by decide),h13]
    simp [padSlots]
  · have he:k=12:=Fin.ext h; subst k
    rw [hj3 _ (by decide),hj2 _ (by decide)]
    simp [padSlots,ht,w]
  · have he:k=10:=Fin.ext h; subst k
    rw [hj3 _ (by decide),h10]; simp [padSlots]
  · have he:k=9:=Fin.ext h; subst k
    rw [h9]; simp [padSlots]
  · have he:k=8:=Fin.ext h; subst k
    simp [padSlots,hh,wh]

#print axioms sixJD_pivots
end
end ChapterSixVolume
