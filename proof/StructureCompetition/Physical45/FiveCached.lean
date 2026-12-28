module
public import StructureCompetition.Physical45.FiveLiteral
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction
open RawPolynomial Marks45 Transition45
noncomputable section
def tagged (v : K) (coord j : Input) : Dual := (v,if coord=j then 1 else 0)
def sideJet (right:Bool) (w : Fin 11→K) (d : Fin 13→K) (v:K) (j : Input) (n:ℕ) : Dual :=
 garm (tagged 1459 .half j) (fun i=>tagged (w i) (.shared i) j)
  (fun i=>tagged (d i) (if right then .right i else .left i) j)
  (tagged v (if right then .q else .p) j) n

def fromSides (w : Fin 11→K) (p q t:K) (j:Input) (A B : ℕ→Dual) (n:ℕ) : Dual :=
 let wm := fun i=>tagged (w i) (.shared i) j
 let u := tagged p .p j
 let v := tagged q .q j
 let L i := v*A i-u*B i
 let H i := B i-A i-wm 8*L i
 con H L n + (v-u)^2*(wm 9*growT wm n+wm 10*growH wm n-tagged t .target j)

theorem split_literal (w : Fin 11→K) (l r:Fin 13→K) (p q t:K) (j:Input) (n:ℕ) :
 dualRow (lit w l r p q t) j n =
 fromSides w p q t j (sideJet false w l p j) (sideJet true w r q j) n := rfl

theorem fromSides_congr {w : Fin 11→K} {p q t:K} {j:Input} {n:ℕ}
 {A B A' B':ℕ→Dual} (ha:∀i≤n,A i=A' i) (hb:∀i≤n,B i=B' i) :
 fromSides w p q t j A B n=fromSides w p q t j A' B' n := by
 unfold fromSides con;dsimp only;congr 1
 apply Finset.sum_congr rfl
 intro i hi
 have h : i ≤ n := by have := Finset.mem_range.mp hi;omega
 have h' : n-i ≤ n := Nat.sub_le .. 
 simp only [tr,ha i h,hb i h,ha _ h',hb _ h']
#print axioms split_literal
#print axioms fromSides_congr
end
end StructureCompetition.Physical45.Radial.FiveReduction
