import SixArrayMeaning
namespace ChapterSixVolume
noncomputable section
structure SixTauRecord where
  Y : Array (Matched sixTauOps)
  H : Array (Matched sixTauOps)
  L : Array (Matched sixTauOps)
  T : Array (Matched sixTauOps)
  G : Array (Matched sixTauOps)
  F : Array (Matched sixTauOps)
  W : Array (Matched sixTauOps)
  J : Array (Matched sixTauOps)
  D : Array (Matched sixTauOps)
  out : Array (Matched sixTauOps)
  a : Matched sixTauOps
  c : Matched sixTauOps
  w : Matched sixTauOps
  wh : Matched sixTauOps
  A : Matched sixTauOps
  B : Matched sixTauOps
  gh : Matched sixTauOps
  lam : Matched sixTauOps
  v : Matched sixTauOps
  z : Matched sixTauOps
  d : Matched sixTauOps
  e : Matched sixTauOps

def sixTauRecord : SixTauRecord :=
  let x:=fun i=>Matched.input sixTauOps i
  let y:=fun i=>Matched.input sixTauOps (12+i)
  let g:=x 0; let r6:=x 1; let n4:=x 2; let n2:=x 3; let n0:=x 4
  let lam:=x 5; let s:=x 6; let q:=x 7; let v:=x 8; let r5:=x 9; let n1:=x 10
  let tau:=x 11; let xi:=y 0; let kap:=y 25
  let half:=Matched.rat (g:=sixTauOps) (1/2)
  let third:=Matched.rat (g:=sixTauOps) (1/3)
  let prod:=product6 tau kap
  let Y:Array (Matched sixTauOps):=((Array.replicate 33 0).set! 32 1).set! 29 1
  let Y:=Y.set! 27 xi
  let slots:Array ℕ:=#[28,26,25,24,23,22,21,20,19,18,17,16,15,14,13,12,11,10,9,8,7,6,5,3]
  let Y:=(List.range 24).foldl (fun Y i=>Y.set! slots[i]! (y (i+1))) Y
  let d:=Matched.rat (g:=sixTauOps) (-3)*half
  let e:=(1-3*v)*half
  let z:=v+xi*third-e
  let h:=z-e-v*d+2*d*e
  let H:Array (Matched sixTauOps):=#[0,0,0,z,0,v,1,0,1]
  let L:Array (Matched sixTauOps):=#[0,e,d,0,1]
  let T:=Array.ofFn (fun i:Fin 13=>prod H L i.val)
  let gh:=g-T[8]!
  let A:=r6-T[6]!-gh
  let B:=r5-T[5]!-v*gh
  let T:=addScaled6 T (#[0,0]++L) A
  let T:=addScaled6 T (Array.ofFn fun i:Fin 6=>prod L #[0,1] i.val) B
  let T:=T.set! 3 (T[3]!-lam*h)
  let G:=addScaled6 T H gh
  let G:=(((G.set! 0 n0).set! 1 n1).set! 2 n2).set! 4 n4
  let F:Array (Matched sixTauOps):=(List.range 20).foldl (fun F k=>
    let i:=32-k
    F.set! (i-12) (Y[i]!-prod F G i)) (Array.replicate 21 0)
  let W:=Array.ofFn (fun i:Fin 13=>Y[i.val]!-prod F G i.val)
  let a:=W[12]!; let c:=W[8]!-a*T[8]!
  let out:=#[11,10,9,7,6,5,3].map (fun i:ℕ=>W[i]!-a*T[i]!-(if i≤8 then c*H[i]! else 0))
  let J:=addScaled6 T L q
  let D:=addScaled6 H L s
  let resid:=fun J D w wh (i:ℕ)=>((F[i]!-prod J D i)-(if i≤12 then w*T[i]! else 0))-(if i≤8 then wh*H[i]! else 0)
  /- Python residual only subtracts these terms when the condition holds.
     Subtracting scalar 0 is the same original Node simplification. -/
  let J:=addScaled6 J H (resid J D 0 0 16)
  let D:=D.set! 2 (D[2]!+resid J D 0 0 14)
  let D:=D.set! 1 (D[1]!+resid J D 0 0 13)
  let w:=resid J D 0 0 12
  let J:=J.set! 2 (J[2]!+resid J D w 0 10)
  let J:=J.set! 1 (J[1]!+resid J D w 0 9)
  let wh:=resid J D w 0 8
  ⟨Y,H,L,T,G,F,W,J,D,out++#[11,7,6,5,3].map (resid J D w wh),a,c,w,wh,A,B,gh,lam,v,z,d,e⟩

theorem sixTauRecord_out : sixTauRecord.out=sixTauMatched := rfl
#print axioms sixTauRecord_out
end
end ChapterSixVolume
