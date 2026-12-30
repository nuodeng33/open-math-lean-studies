import Std

/-! The scalar five-weight tests with u = b/(1+t). The weights are
multiplied by 1+t, so that all moments are affine polynomials. -/
namespace Kummer.Variance

def test (b x q t : Rat) :=
  let a := 1 + t
  let j := b * (8*x)
  let k := b * (30*x^2)
  let l := b * (60*x^3)
  let g := a * ((105/2)*x^4)
  let A := a+j+k+l+g
  let M := j+2*k+3*l+4*g
  let S := j+4*k+9*l+16*g
  144*(A*S-M^2)^2-q^2*A*M*(16*A-S)*(20*A+9*M)

def quartic (a b c d e t : Rat) : Rat := a+t*(b+t*(c+t*(d+t*e)))

theorem positive (a b c d e t : Rat)
    (ht : 0 ≤ t) (h : 0<a ∧ 0<b ∧ 0<c ∧ 0<d ∧ 0<e) :
    0 < quartic a b c d e t := by
  rcases h with ⟨ha,hb,hc,hd,he⟩
  have h1 := Rat.mul_nonneg ht (show 0 ≤ e by grind)
  have h2 := Rat.mul_nonneg ht (show 0 ≤ d+t*e by grind)
  have h3 := Rat.mul_nonneg ht (show 0 ≤ c+t*(d+t*e) by grind)
  have h4 := Rat.mul_nonneg ht (show 0 ≤ b+t*(c+t*(d+t*e)) by grind)
  unfold quartic
  grind

set_option maxHeartbeats 900000
set_option maxRecDepth 3500

theorem case0 (t : Rat) (ht : 0 ≤ t) :
    0 < test (2/9) (3/10) (1) t := by
  have identity : test (2/9) (3/10) (1) t =
      quartic (43786550086171/450000000000)
        (50609481685727999/1350000000000)
        (26194698492439753/450000000000)
        (4447451596311797/150000000000)
        (620858524293/125000000) t := by
    unfold test quartic
    grind
  rw [identity]
  exact positive _ _ _ _ _ _ ht (by decide +kernel)

theorem case1 (t : Rat) (ht : 0 ≤ t) :
    0 < test (1/4) (3/10) (19/20) t := by
  have identity : test (1/4) (3/10) (19/20) t =
      quartic (28367185585215651/160000000000000)
        (14666436587332270881/320000000000000)
        (21585877466562963081/320000000000000)
        (5196827591836503351/160000000000000)
        (256628607301773/50000000000) t := by
    unfold test quartic
    grind
  rw [identity]
  exact positive _ _ _ _ _ _ ht (by decide +kernel)

theorem case2 (t : Rat) (ht : 0 ≤ t) :
    0 < test (1/2) (13/50) (347/500) t := by
  have identity : test (1/2) (13/50) (347/500) t =
      quartic (127985817263361716762056386927/762939453125000000000000000)
        (86780002220598387486607763238687/1525878906250000000000000000)
        (44407537886098133926066286927281/762939453125000000000000000)
        (27855527919581727171724231289729/1525878906250000000000000000)
        (13849149126612062595813117/7629394531250000000000) t := by
    unfold test quartic
    grind
  rw [identity]
  exact positive _ _ _ _ _ _ ht (by decide +kernel)

theorem case3 (t : Rat) (ht : 0 ≤ t) :
    0 < test (19/20) (21/100) (131/250) t := by
  have identity : test (19/20) (21/100) (131/250) t =
      quartic (14976866323235136110971034924935761/62500000000000000000000000000000)
        (6573260912440658637229539315976773441/125000000000000000000000000000000)
        (2302456484319794223365065927749541983/62500000000000000000000000000000)
        (800802966198053193834518507248456047/125000000000000000000000000000000)
        (2605073711030340966080227773/7812500000000000000000000) t := by
    unfold test quartic
    grind
  rw [identity]
  exact positive _ _ _ _ _ _ ht (by decide +kernel)

theorem original :
    0 < test 1 (208094882/10^9) (514100188329/10^12) 0 ∧
    test 1 (208094882/10^9) (514100188330/10^12) 0 < 0 := by
  decide +kernel

#print axioms positive
#print axioms case0
#print axioms case1
#print axioms case2
#print axioms case3
#print axioms original
end Kummer.Variance
