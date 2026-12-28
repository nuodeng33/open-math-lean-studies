import SevenResidueDual
import SevenArmFrame

/-! The thirteen expressions and their first derivatives are read from
the real arm formula, with every division justified separately. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenPlace
open Marks45 SevenActual
noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 1500000

def dualArm (k n v Y z : Dual) : Fin 13 → Dual :=
  let h := (((Dual.val 1).neg).div (Dual.val 3))
  let j := (((Dual.val 671).neg).div (Dual.val 516))
  let m := (((Dual.val 783751277).neg).div (Dual.val 183184128))
  let x := (((Dual.val 1).neg).sub Y)
  let D := ((Dual.val 1).sub (((Dual.val 4).mul v).mul x))
  let B := (Y.add v)
  let J := ((((Dual.val 1).add (((Dual.val 4).mul x).mul Y)).sub (z.mul D)).div (Dual.val 2))
  let K := ((((((Dual.val 2).mul Y).add (((Dual.val 4).mul x).mul (Y.mul Y))).sub ((((Dual.val 2).mul z).mul Y).mul D)).add (v.mul ((Dual.val 1).sub ((z.mul z).mul D)))).div (Dual.val 4))
  let ph3 := (((Dual.val 1).sub ((Dual.val 2).mul v)).sub J)
  let ph2 := (K.neg)
  let c0 := ((((((Dual.val 155).div (Dual.val 258)).add (v.mul (((Dual.val 407).div (Dual.val 258)).sub ((Dual.val 155).div (Dual.val 258))))).sub (h.mul B)).sub j).sub ((Dual.val 2).mul x))
  let c1 := (((((((Dual.val 889).neg).div (Dual.val 258)).add (v.mul (((Dual.val 953).div (Dual.val 516)).sub (((Dual.val 889).neg).div (Dual.val 258))))).sub (j.mul B)).sub J).sub (h.mul ph3))
  let d0 := (((((Dual.val 814281965).div (Dual.val 91592064)).add (v.mul (((Dual.val 762497903).div (Dual.val 91592064)).sub ((Dual.val 814281965).div (Dual.val 91592064))))).sub m).sub (h.mul ((((Dual.val 2).mul j).mul v).add (Dual.val 1))))
  let d1 := (((((((((Dual.val 2195570761).neg).div (Dual.val 91592064)).add (v.mul (((Dual.val 51748235).div (Dual.val 20353792)).sub (((Dual.val 2195570761).neg).div (Dual.val 91592064))))).sub (B.mul m)).sub (h.mul c0)).sub (v.mul (j.mul j))).sub j).sub x)
  let K1 := ((c0.sub (((Dual.val 2).mul v).mul c1)).div D)
  let E1 := ((((Dual.val 2).mul c1).sub (((Dual.val 4).mul x).mul c0)).div D)
  let K2 := ((d0.sub (((Dual.val 2).mul v).mul d1)).div D)
  let E2 := ((((Dual.val 2).mul d1).sub (((Dual.val 4).mul x).mul d0)).div D)
  let c := ((((Dual.val 769).neg).div (Dual.val 86)).add (v.mul (((Dual.val 29).div (Dual.val 12)).sub (((Dual.val 769).neg).div (Dual.val 86)))))
  let d := ((((Dual.val 428696081).neg).div (Dual.val 10176896)).add (v.mul (((Dual.val 79602215).div (Dual.val 4260096)).sub (((Dual.val 428696081).neg).div (Dual.val 10176896)))))
  ![x,
    (Y.add (v.mul z)),
    ((Dual.val 1).sub z),
    (k.mul K1),
    (k.mul E1),
    ((n.mul K1).add ((k.mul k).mul K2)),
    ((n.mul E1).add ((k.mul k).mul E2)),
    ph3,
    ph2,
    (((Dual.val 1).neg).add ((Dual.val 4).mul v)),
    (((Dual.val 1).neg).add ((Dual.val 5).mul v)),
    (k.mul c),
    ((n.mul c).add ((k.mul k).mul (((d.sub (x.mul (K1.mul K1))).sub ((K1.mul E1).div (Dual.val 2))).sub ((v.mul (E1.mul E1)).div (Dual.val 4)))))]

theorem dual_arm {u : ℝ} {k n v Y z : ℝ → ℝ} {a b c d e : Dual}
    (hk : Dual.At u k a) (hn : Dual.At u n b) (hv : Dual.At u v c)
    (hY : Dual.At u Y d) (hz : Dual.At u z e)
    (hDsafe : 1-4*c.base*(-1-d.base) ≠ 0) (i : Fin 13) :
    Dual.At u (fun t => armCore (k t) (n t) (v t) (Y t) (z t) i) (dualArm a b c d e i) := by
  have hh := (((Dual.At.num (u:=u) 1).neg).div (Dual.At.num (u:=u) 3) (by decide +kernel))
  have hj := (((Dual.At.num (u:=u) 671).neg).div (Dual.At.num (u:=u) 516) (by decide +kernel))
  have hm := (((Dual.At.num (u:=u) 783751277).neg).div (Dual.At.num (u:=u) 183184128) (by decide +kernel))
  have hx := (((Dual.At.num (u:=u) 1).neg).sub hY)
  have hD := ((Dual.At.num (u:=u) 1).sub (((Dual.At.num (u:=u) 4).mul hv).mul hx))
  have hB := (hY.add hv)
  have hJ := ((((Dual.At.num (u:=u) 1).add (((Dual.At.num (u:=u) 4).mul hx).mul hY)).sub (hz.mul hD)).div (Dual.At.num (u:=u) 2) (by decide +kernel))
  have hK := ((((((Dual.At.num (u:=u) 2).mul hY).add (((Dual.At.num (u:=u) 4).mul hx).mul (hY.sq))).sub ((((Dual.At.num (u:=u) 2).mul hz).mul hY).mul hD)).add (hv.mul ((Dual.At.num (u:=u) 1).sub ((hz.sq).mul hD)))).div (Dual.At.num (u:=u) 4) (by decide +kernel))
  have hph3 := (((Dual.At.num (u:=u) 1).sub ((Dual.At.num (u:=u) 2).mul hv)).sub hJ)
  have hph2 := (hK.neg)
  have hc0 := ((((((Dual.At.num (u:=u) 155).div (Dual.At.num (u:=u) 258) (by decide +kernel)).add (hv.mul (((Dual.At.num (u:=u) 407).div (Dual.At.num (u:=u) 258) (by decide +kernel)).sub ((Dual.At.num (u:=u) 155).div (Dual.At.num (u:=u) 258) (by decide +kernel))))).sub (hh.mul hB)).sub hj).sub ((Dual.At.num (u:=u) 2).mul hx))
  have hc1 := (((((((Dual.At.num (u:=u) 889).neg).div (Dual.At.num (u:=u) 258) (by decide +kernel)).add (hv.mul (((Dual.At.num (u:=u) 953).div (Dual.At.num (u:=u) 516) (by decide +kernel)).sub (((Dual.At.num (u:=u) 889).neg).div (Dual.At.num (u:=u) 258) (by decide +kernel))))).sub (hj.mul hB)).sub hJ).sub (hh.mul hph3))
  have hd0 := (((((Dual.At.num (u:=u) 814281965).div (Dual.At.num (u:=u) 91592064) (by decide +kernel)).add (hv.mul (((Dual.At.num (u:=u) 762497903).div (Dual.At.num (u:=u) 91592064) (by decide +kernel)).sub ((Dual.At.num (u:=u) 814281965).div (Dual.At.num (u:=u) 91592064) (by decide +kernel))))).sub hm).sub (hh.mul ((((Dual.At.num (u:=u) 2).mul hj).mul hv).add (Dual.At.num (u:=u) 1))))
  have hd1 := (((((((((Dual.At.num (u:=u) 2195570761).neg).div (Dual.At.num (u:=u) 91592064) (by decide +kernel)).add (hv.mul (((Dual.At.num (u:=u) 51748235).div (Dual.At.num (u:=u) 20353792) (by decide +kernel)).sub (((Dual.At.num (u:=u) 2195570761).neg).div (Dual.At.num (u:=u) 91592064) (by decide +kernel))))).sub (hB.mul hm)).sub (hh.mul hc0)).sub (hv.mul (hj.sq))).sub hj).sub hx)
  have hK1 := ((hc0.sub (((Dual.At.num (u:=u) 2).mul hv).mul hc1)).div hD hDsafe)
  have hE1 := ((((Dual.At.num (u:=u) 2).mul hc1).sub (((Dual.At.num (u:=u) 4).mul hx).mul hc0)).div hD hDsafe)
  have hK2 := ((hd0.sub (((Dual.At.num (u:=u) 2).mul hv).mul hd1)).div hD hDsafe)
  have hE2 := ((((Dual.At.num (u:=u) 2).mul hd1).sub (((Dual.At.num (u:=u) 4).mul hx).mul hd0)).div hD hDsafe)
  have hc := ((((Dual.At.num (u:=u) 769).neg).div (Dual.At.num (u:=u) 86) (by decide +kernel)).add (hv.mul (((Dual.At.num (u:=u) 29).div (Dual.At.num (u:=u) 12) (by decide +kernel)).sub (((Dual.At.num (u:=u) 769).neg).div (Dual.At.num (u:=u) 86) (by decide +kernel)))))
  have hd := ((((Dual.At.num (u:=u) 428696081).neg).div (Dual.At.num (u:=u) 10176896) (by decide +kernel)).add (hv.mul (((Dual.At.num (u:=u) 79602215).div (Dual.At.num (u:=u) 4260096) (by decide +kernel)).sub (((Dual.At.num (u:=u) 428696081).neg).div (Dual.At.num (u:=u) 10176896) (by decide +kernel)))))
  fin_cases i
  · exact hx
  · exact (hY.add (hv.mul hz))
  · exact ((Dual.At.num (u:=u) 1).sub hz)
  · exact (hk.mul hK1)
  · exact (hk.mul hE1)
  · exact ((hn.mul hK1).add ((hk.sq).mul hK2))
  · exact ((hn.mul hE1).add ((hk.sq).mul hE2))
  · exact hph3
  · exact hph2
  · exact (((Dual.At.num (u:=u) 1).neg).add ((Dual.At.num (u:=u) 4).mul hv))
  · exact (((Dual.At.num (u:=u) 1).neg).add ((Dual.At.num (u:=u) 5).mul hv))
  · exact (hk.mul hc)
  · exact ((hn.mul hc).add ((hk.sq).mul (((hd.sub (hx.mul (hK1.sq))).sub ((hK1.mul hE1).div (Dual.At.num (u:=u) 2) (by decide +kernel))).sub ((hv.mul (hE1.sq)).div (Dual.At.num (u:=u) 4) (by decide +kernel)))))

#print axioms dual_arm
end
end StructureCompetition.Physical45.CompensationRoots.SevenPlace
