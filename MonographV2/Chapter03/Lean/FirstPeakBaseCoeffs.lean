import FirstPeakLayerMap
import FirstPeakHead

/-! Elementary slot projections at a monomial target with a free prefix. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Wide
open SecondPole
variable {K : Type} [Field K]

structure Zone (d : Division K) : Prop where
  target : Centered d.Y 32
  base : Centered d.T 12
  octic : Centered d.V 8
  fourth : Centered d.W 4
  eq : d.T=d.L+d.V*d.W
  degree : d.L.natDegree≤6
  P11 : (pOf d.Y d.T).coeff 11=d.P
  L6 : d.L.coeff 6=d.F
  L5 : d.L.coeff 5=d.G

theorem zone [CharZero K] (w : RowInput K) (p : K) : Zone (trial ((X:K[X])^32) w p) := by
  let d := trial ((X:K[X])^32) w p
  have hy : Centered d.Y 32 := by
    have t := NormalB.target_top (fun _ : Fin 31 => (0:K))
    change Centered ((X:K[X])^32) 32
    simpa [NormalB.target,NormalB.series] using t
  have ht : Centered d.T 12 := prefix_top _ _ _
  obtain ⟨a,b,c,f,_⟩ := free_rows (Y:=d.Y) hy w p
  have e : d.T=d.L+d.V*d.W := (modByMonic_add_div _ _).symm
  have j : d.L.coeff 7=0 := a
  exact ⟨hy,ht,v_top hy ht,w_top hy ht,e,degree_drop_of_coeff
    (Nat.le_of_lt_succ (show d.L.natDegree<8 from l_bound hy ht)) j (by decide),f,b,c⟩

variable {d : Division K} (h : Zone d)
include h

theorem plain :
    let q := column d 0 1 0 0
    cut d.V 6 q= -2*d.F ∧ cut d.V 5 q= -2*d.G ∧ cut d.V 3 q=d.P-2*d.L.coeff 3 := by
  have z : column d 0 1 0 0= -(C 2*d.L)+C d.P*X^3 := by
    simp [column,slope,B,h.P11]
  dsimp only
  rw [z]
  norm_num [cut,coeff_add,coeff_neg,coeff_C_mul,coeff_X_pow,h.L5,h.L6,
    coeff_eq_zero_above h.degree (by decide : 6<8)]
  ring

theorem product_L :
    (d.W*d.L).coeff 7=d.L.coeff 3+d.W.coeff 2*d.G+d.W.coeff 1*d.F := by
  rw [coeff_window h.fourth.degree.le h.degree 7 (by decide)]
  have w3 : d.W.coeff 3=0 := h.fourth.prev (by decide)
  norm_num [divWindow,w3,h.fourth.top,h.L6,h.L5]
  ring

theorem product_J (r : K) :
    ((d.W+C r*X)*J d.V (pOf d.Y d.T) 1 0 r).coeff 7= -d.P := by
  have a : (d.W+C r*X).natDegree≤4 := bound_add_same h.fourth.degree.le
    (by compute_degree!)
  have b : (J d.V (pOf d.Y d.T) 1 0 r).natDegree≤3 := by unfold J;dsimp only;compute_degree!
  rw [coeff_window a b 7 (by decide)]
  norm_num [divWindow,J,h.P11,h.fourth.top,coeff_C_mul,coeff_X_pow,coeff_C]

theorem fifth_link (hv : d.V.coeff 5=0) (ha : d.V.coeff 3=0) (hl : d.W.coeff 1=0) :
    d.T.coeff 5=d.V.coeff 1+d.G := by
  rw [h.eq,coeff_add,h.L5,mul_comm d.V d.W,
    coeff_window h.fourth.degree.le h.octic.degree.le 5 (by decide)]
  have w3 : d.W.coeff 3=0 := h.fourth.prev (by decide)
  norm_num [divWindow,hv,ha,hl,w3,h.fourth.top]
  ring

#print axioms zone
#print axioms plain
#print axioms product_L
#print axioms product_J
#print axioms fifth_link
end Wide
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
