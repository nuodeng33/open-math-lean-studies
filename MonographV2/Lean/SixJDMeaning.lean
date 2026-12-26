import SixTauDecoded
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

theorem product6_array_13_9 {g:Array GraphOp} (tau kap:Matched g)
    (A B:Array (Matched g)) (ha:A.size=13) (hb:B.size=9) (k:Fin 22) (x:ℕ→ℝ):
    (product6 tau kap A B k.val).meaning x=
    slotConvolution (tau.meaning x) (kap.meaning x) (meaningVec (n:=13) A x) (meaningVec (n:=9) B x) k := by
  nth_rw 1 [←matched_array_ofFn A ha]
  nth_rw 1 [←matched_array_ofFn B hb]
  exact product6_meaning_13_9 tau kap _ _ k x

theorem meaningVec_set_add {g:Array GraphOp} {n:Nat} (A:Array (Matched g)) (ha:A.size=n)
    (j:Fin n) (r:Matched g) (x:Nat→ℝ):
    meaningVec (A.set! j.val (A[j.val]!+r)) x=
      Function.update (meaningVec A x) j (meaningVec A x j+r.meaning x):=by
  rw [meaningVec_set A ha j _ x,Matched.meaning_add]
  rfl

structure MatchedJDRecord (g:Array GraphOp) where
  J : Array (Matched g)
  D : Array (Matched g)
  w : Matched g
  wh : Matched g

def matchedJD {g:Array GraphOp} (tau kap:Matched g) (F T H L:Array (Matched g)) (q s:Matched g):MatchedJDRecord g :=
  let J:=addScaled6 T L q
  let D:=addScaled6 H L s
  let resid:=fun J D w wh (i:ℕ)=>((F[i]!-product6 tau kap J D i)-(if i≤12 then w*T[i]! else 0))-(if i≤8 then wh*H[i]! else 0)
  let J:=addScaled6 J H (resid J D 0 0 16)
  let D:=D.set! 2 (D[2]!+resid J D 0 0 14)
  let D:=D.set! 1 (D[1]!+resid J D 0 0 13)
  let w:=resid J D 0 0 12
  let J:=J.set! 2 (J[2]!+resid J D w 0 10)
  let J:=J.set! 1 (J[1]!+resid J D w 0 9)
  let wh:=resid J D w 0 8
  ⟨J,D,w,wh⟩

/-- All actual array updates in the original JD solver commute with the
real semantic map; the concrete polynomial vector solver is exactly
the same 7 pivot corrections. -/
theorem matchedJD_meaning {g:Array GraphOp} (tau kap:Matched g)
    (F T H L:Array (Matched g)) (q s:Matched g) (x:ℕ→ℝ)
    (_hF:F.size=21) (hT:T.size=13) (hH:H.size=9) (hL:L.size=5):
    let R:=matchedJD tau kap F T H L q s
    let R':=sixJD (tau.meaning x) (kap.meaning x) (meaningVec F x) (meaningVec T x) (meaningVec H x) (meaningVec L x) (q.meaning x) (s.meaning x)
    meaningVec R.J x=R'.J ∧ meaningVec R.D x=R'.D ∧ R.w.meaning x=R'.w ∧ R.wh.meaning x=R'.wh := by
  let f:Fin 21→ℝ:=meaningVec F x; let t:Fin 13→ℝ:=meaningVec T x
  let h:Fin 9→ℝ:=meaningVec H x; let l:Fin 5→ℝ:=meaningVec L x
  let α:=tau.meaning x; let β:=kap.meaning x
  let res:=fun (J D:Array (Matched g)) (w wh:Matched g) (i:ℕ)=>((F[i]!-product6 tau kap J D i)-(if i≤12 then w*T[i]! else 0))-(if i≤8 then wh*H[i]! else 0)
  let J0:=addScaled6 T L q; let D0:=addScaled6 H L s
  let j0:=t+q.meaning x•padSlots (m:=13) l
  let d0:=h+s.meaning x•padSlots (m:=9) l
  obtain ⟨hJ0,hj0⟩:=meaningVec_addScaled T L hT hL (by decide) q x
  obtain ⟨hD0,hd0⟩:=meaningVec_addScaled H L hH hL (by decide) s x
  change J0.size=13 at hJ0
  change D0.size=9 at hD0
  change meaningVec J0 x=j0 at hj0
  change meaningVec D0 x=d0 at hd0
  have res_eq : ∀ (J D:Array (Matched g)) (hj:J.size=13) (hd:D.size=9) (w wh:Matched g)
      (i:Fin 21),
      (res J D w wh i.val).meaning x=
      f i-slotConvolution α β (meaningVec (n:=13) J x) (meaningVec (n:=9) D x) (⟨i.val,by omega⟩:Fin 22)
      -w.meaning x*padSlots t (⟨i.val,by omega⟩:Fin 22)-wh.meaning x*padSlots h (⟨i.val,by omega⟩:Fin 22) := by
    intro J D hj hd w wh i
    unfold res
    simp only [Matched.meaning_sub]
    rw [product6_array_13_9 tau kap J D hj hd ⟨i.val,by omega⟩ x]
    have hT:(if i.val≤12 then w*T[i.val]! else 0).meaning x=
        w.meaning x*padSlots t (⟨i.val,by omega⟩:Fin 22):=by
      by_cases ht:i.val<13
      · have hle:i.val≤12:=by omega
        simp [hle,ht,padSlots,t,meaningVec]
      · have hn:¬i.val≤12:=by omega
        simp [hn,ht,padSlots]
    have hH:(if i.val≤8 then wh*H[i.val]! else 0).meaning x=
        wh.meaning x*padSlots h (⟨i.val,by omega⟩:Fin 22):=by
      by_cases hh:i.val<9
      · have hle:i.val≤8:=by omega
        simp [hle,hh,padSlots,h,meaningVec]
      · have hn:¬i.val≤8:=by omega
        simp [hn,hh,padSlots]
    rw [hT,hH]
    rfl
  let p:=res J0 D0 0 0 16
  let p':=f 16-slotConvolution α β j0 d0 16
  have hp:p.meaning x=p':=by
    change (res J0 D0 0 0 (16:Fin 21).val).meaning x=_
    rw [res_eq J0 D0 hJ0 hD0 0 0 (16:Fin 21),hj0,hd0]
    simp [p']
  let J1:=addScaled6 J0 H p; let j1:=j0+p'•padSlots (m:=13) h
  obtain ⟨hJ1,hj1⟩:=meaningVec_addScaled J0 H hJ0 hH (by decide) p x
  change J1.size=13 at hJ1
  have hj1':meaningVec J1 x=j1:=by simpa [J1,j1,hj0,hp] using hj1
  let r14:=res J1 D0 0 0 14
  let D1:=D0.set! 2 (D0[2]!+r14)
  let d1:=Function.update d0 (2:Fin 9) (d0 2+f 14-slotConvolution α β j1 d0 14)
  have hD1:D1.size=9:=by simp [D1,hD0]
  have hr14:r14.meaning x=f 14-slotConvolution α β j1 d0 14:=by
    change (res J1 D0 0 0 (14:Fin 21).val).meaning x=_
    rw [res_eq J1 D0 hJ1 hD0 0 0 (14:Fin 21),hj1',hd0]; simp
  have hd1:meaningVec D1 x=d1:=by
    have hu:meaningVec D1 x=Function.update (meaningVec D0 x) (2:Fin 9) (meaningVec D0 x 2+r14.meaning x):=
      meaningVec_set_add D0 hD0 (2:Fin 9) r14 x
    rw [hu,hd0,hr14]
    exact congrArg (Function.update d0 (2:Fin 9)) (by ring)
  let r13:=res J1 D1 0 0 13
  let D2:=D1.set! 1 (D1[1]!+r13)
  let d2:=Function.update d1 (1:Fin 9) (d1 1+f 13-slotConvolution α β j1 d1 13)
  have hD2:D2.size=9:=by simp [D2,hD1]
  have hr13:r13.meaning x=f 13-slotConvolution α β j1 d1 13:=by
    change (res J1 D1 0 0 (13:Fin 21).val).meaning x=_
    rw [res_eq J1 D1 hJ1 hD1 0 0 (13:Fin 21),hj1',hd1]; simp
  have hd2:meaningVec D2 x=d2:=by
    have hu:meaningVec D2 x=Function.update (meaningVec D1 x) (1:Fin 9) (meaningVec D1 x 1+r13.meaning x):=
      meaningVec_set_add D1 hD1 (1:Fin 9) r13 x
    rw [hu,hd1,hr13]
    exact congrArg (Function.update d1 (1:Fin 9)) (by ring)
  let w:=res J1 D2 0 0 12
  let w':=f 12-slotConvolution α β j1 d2 12
  have hw:w.meaning x=w':=by
    change (res J1 D2 0 0 (12:Fin 21).val).meaning x=_
    rw [res_eq J1 D2 hJ1 hD2 0 0 (12:Fin 21),hj1',hd2]; simp [w']
  let r10:=res J1 D2 w 0 10
  let J2:=J1.set! 2 (J1[2]!+r10)
  let j2:=Function.update j1 (2:Fin 13) (j1 2+f 10-slotConvolution α β j1 d2 10-w'*t 10)
  have hJ2:J2.size=13:=by simp [J2,hJ1]
  have hr10:r10.meaning x=f 10-slotConvolution α β j1 d2 10-w'*t 10:=by
    change (res J1 D2 w 0 (10:Fin 21).val).meaning x=_
    rw [res_eq J1 D2 hJ1 hD2 w 0 (10:Fin 21),hj1',hd2,hw]; simp [padSlots]
  have hj2:meaningVec J2 x=j2:=by
    have hu:meaningVec J2 x=Function.update (meaningVec J1 x) (2:Fin 13) (meaningVec J1 x 2+r10.meaning x):=
      meaningVec_set_add J1 hJ1 (2:Fin 13) r10 x
    rw [hu,hj1',hr10]
    exact congrArg (Function.update j1 (2:Fin 13)) (by ring)
  let r9:=res J2 D2 w 0 9
  let J3:=J2.set! 1 (J2[1]!+r9)
  let j3:=Function.update j2 (1:Fin 13) (j2 1+f 9-slotConvolution α β j2 d2 9-w'*t 9)
  have hJ3:J3.size=13:=by simp [J3,hJ2]
  have hr9:r9.meaning x=f 9-slotConvolution α β j2 d2 9-w'*t 9:=by
    change (res J2 D2 w 0 (9:Fin 21).val).meaning x=_
    rw [res_eq J2 D2 hJ2 hD2 w 0 (9:Fin 21),hj2,hd2,hw]; simp [padSlots]
  have hj3:meaningVec J3 x=j3:=by
    have hu:meaningVec J3 x=Function.update (meaningVec J2 x) (1:Fin 13) (meaningVec J2 x 1+r9.meaning x):=
      meaningVec_set_add J2 hJ2 (1:Fin 13) r9 x
    rw [hu,hj2,hr9]
    exact congrArg (Function.update j2 (1:Fin 13)) (by ring)
  let wh:=res J3 D2 w 0 8
  let wh':=f 8-slotConvolution α β j3 d2 8-w'*t 8
  have hwh:wh.meaning x=wh':=by
    change (res J3 D2 w 0 (8:Fin 21).val).meaning x=_
    rw [res_eq J3 D2 hJ3 hD2 w 0 (8:Fin 21),hj3,hd2,hw]; simp [padSlots,wh']
  change meaningVec J3 x=j3 ∧ meaningVec D2 x=d2 ∧ w.meaning x=w' ∧ wh.meaning x=wh'
  exact ⟨hj3,hd2,hw,hwh⟩

#print axioms matchedJD_meaning
end
end ChapterSixVolume
