import MatrixCertificates.MultiplicationChart
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Exact equality of the four rational 33-parameter B circuits.
The two positive representatives have a full set of sampled directional derivatives in characteristic 101. The Python companion also checks the four coefficient determinants. -/

namespace MF25.FourRealBranches
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable {K : Type*} [Field K] [CharZero K]

def wire {R : Type*} [One R] [Add R] [Mul R] (t : ℕ → R) (x : R) : R :=
  let q2 := x*x
  let q4 := q2*(q2+t 0*x)
  let q8 := (q4+(t 1+1)*q2+t 2*x)*(q4+t 1*q2+t 3*x)
  let q12 := (q8+t 4*x+t 5*q2+t 6*q4)*(q4+t 7*x+t 8*q2)
  let q20 := (q12+t 9*x+t 10*q2+t 11*q4+t 12*q8)*(q8+t 13*x+t 14*q2+t 15*q4)
  let q32 := (q20+t 16*x+t 17*q2+t 18*q4+t 19*q8+t 20*q12)*
             (q12+t 21*x+t 22*q2+t 23*q4+t 24*q8)
  t 25+t 26*x+t 27*q2+t 28*q4+t 29*q8+t 30*q12+t 31*q20+t 32*q32

def first (e : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | 2 => -4*e
  | 3 => 6*e
  | 4 => 14/5*e
  | 5 => 726/25
  | 6 => -56/25
  | 7 => -3*e
  | 8 => -1
  | 9 => 2*e
  | 10 => 1604/25
  | 11 => 564/25
  | 12 => 56/25
  | 13 => 6*e
  | 14 => 18
  | 15 => -4
  | 16 => -18*e
  | 17 => 3012/25
  | 18 => 2092/25
  | 19 => 68/25
  | 20 => 3
  | 21 => -9*e
  | 22 => -171/25
  | 23 => 639/25
  | 24 => 6/25
  | 25 => -72
  | 26 => 0
  | 27 => 20124/25
  | 28 => 4884/25
  | 29 => 336/25
  | 30 => 6
  | 31 => 6
  | 32 => 1
  | _ => 0
def second (e : K) : ℕ → K
  | 0 => 0
  | 1 => 1
  | 2 => -4*e
  | 3 => 6*e
  | 4 => 14/5*e
  | 5 => 726/25
  | 6 => -56/25
  | 7 => -3*e
  | 8 => -1
  | 9 => -9*e
  | 10 => -171/25
  | 11 => 639/25
  | 12 => 6/25
  | 13 => 6*e
  | 14 => 18
  | 15 => -4
  | 16 => 9*e
  | 17 => 2187/25
  | 18 => 1317/25
  | 19 => 168/25
  | 20 => 3
  | 21 => 2*e
  | 22 => 1604/25
  | 23 => 564/25
  | 24 => 56/25
  | 25 => -72
  | 26 => 0
  | 27 => 20124/25
  | 28 => 4884/25
  | 29 => 336/25
  | 30 => 6
  | 31 => -4
  | 32 => 1
  | _ => 0

def octic (x : K) := x^8+3*x^6+2*x^5-2*x^4+8*x^3-6*x^2+6*x+3
def quartic (x : K) := x^4-x^2+x+2
def target (x : K) :=
   octic x*octic (-x)*quartic x*quartic (-x)*(x^8+3*x^6-2)

omit [CharZero K] in theorem target_even (x : K) : target (-x) = target x := by
  unfold target
  simp only [neg_neg]
  ring

theorem first_pos (x : K) : wire (first 1) x = target x := by
  norm_num [wire, first, target, octic, quartic]
  ring

theorem first_neg (x : K) : wire (first (-1)) x = target x := by
  norm_num [wire, first, target, octic, quartic]
  ring

theorem second_pos (x : K) : wire (second 1) x = target x := by
  norm_num [wire, second, target, octic, quartic]
  ring

theorem second_neg (x : K) : wire (second (-1)) x = target x := by
  norm_num [wire, second, target, octic, quartic]
  ring

#print axioms MF25.FourRealBranches.first_pos
#print axioms MF25.FourRealBranches.first_neg
#print axioms MF25.FourRealBranches.second_pos
#print axioms MF25.FourRealBranches.second_neg



section Modular

open MultiplicationBudget.Chart Polynomial
local instance : Fact (Nat.Prime 101) := ⟨by decide⟩
abbrev K101 := ZMod 101

/-- The normalized circuit is natural under maps preserving its three operations. -/
theorem wire_map {R S : Type*} [One R] [Add R] [Mul R] [One S] [Add S] [Mul S]
    (φ : R → S) (one : φ 1 = 1) (add : ∀ a b, φ (a+b) = φ a + φ b)
    (mul : ∀ a b, φ (a*b) = φ a * φ b) (z : ℕ → R) (x : R) :
    φ (wire z x) = wire (φ ∘ z) (φ x) := by simp only [wire,one,add,mul,Function.comp_apply]

/-- Actual one-variable directional polynomial, with all 33 raw parameters varied. -/
noncomputable def along {R : Type*} [Field R] (z d : ℕ → R) (x : R) : R[X] :=
  wire (fun k => C (z k) + X*C (d k)) (C x)

noncomputable def atZero {R : Type*} [Field R] (p : R[X]) : Jet R :=
  ⟨p.eval 0, p.derivative.eval 0⟩

/-- The dual-number response equals the directional derivative of the original wire. -/
theorem slope_along {R : Type*} [Field R] (z d : ℕ → R) (x : R) :
    (along z d x).derivative.eval 0 =
      (wire (fun k => (⟨z k,d k⟩ : Jet R)) ⟨x,0⟩).slope := by
  have ho : atZero (1 : R[X]) = 1 := by apply Jet.mk.injEq .. |>.mpr; simp
  have ha (p q : R[X]) : atZero (p+q) = atZero p + atZero q := by
    apply Jet.mk.injEq .. |>.mpr
    simp [atZero]
  have hm (p q : R[X]) : atZero (p*q) = atZero p * atZero q := by
    apply Jet.mk.injEq .. |>.mpr
    simp [atZero,derivative_mul, add_comm]
  have he := wire_map atZero ho ha hm (fun k => C (z k) + X*C (d k)) (C x)
  have hz : atZero ∘ (fun k => C (z k) + X*C (d k)) = fun k => (⟨z k,d k⟩ : Jet R) := by
    funext k
    apply Jet.mk.injEq .. |>.mpr
    simp [derivative_mul]
  have hx : atZero (C x) = ⟨x,0⟩ := by apply Jet.mk.injEq .. |>.mpr; simp
  rw [hz,hx] at he
  exact congrArg Jet.slope he

private def firstSeeds : ℕ → ℕ
  | 0 => 1178937362845044205129562889288440142584314994988769093700898309701
  | 1 => 100041757057244970287988069662365837462709992627663601109567785552
  | 2 => 601541480799575237898105296321049296443787743541080566333217950316
  | 3 => 1036433071442966407642460702386855906635633767913377730665838929012
  | 4 => 510070960652598371418157608907944109011983195969524652153431404751
  | 5 => 219434058920992002196196884273743173450291633969877728628502808594
  | 6 => 1158137836153788032411770892250880715670988589106024368675650569622
  | 7 => 1265003669945022119836305494551801374745660146044707210934104968317
  | 8 => 913882150394426113099053919197918255416186331090300141284695882258
  | 9 => 357531475194985616682243633920166221488275242540136061368241206994
  | 10 => 300980811407609727276677754746202996844981335355307665069238303016
  | 11 => 822634251204691117883068655786190216317610070238345045905315953723
  | 12 => 329261445607254409218150253381680192299439667604983403575388756596
  | 13 => 261701009624929362325943222010464465235547724225952522203358819083
  | 14 => 936410530516925919752546284546460028891553743356324380504805937175
  | 15 => 1108931848503151782769015884148512201829079612622835711454367210127
  | 16 => 227494812163102017637443448230039491149835606011623527943455488152
  | 17 => 1110515395237760108500414180620939029400892006707442048020688780782
  | 18 => 936128894244700478868896672713481780008941583496337771358422941380
  | 19 => 270870088571074412829128221773232649441655106913121919889777015237
  | 20 => 320750213064316651666724322193514315228968762199868466258083213335
  | 21 => 812411229454852195383439092315713966004853191361130384901654264167
  | 22 => 300234882381550770933724723298326809892406421749954350545352375666
  | 23 => 364872987491606627449203086413334405082386314999765172893503416419
  | 24 => 914029945660646846217673212321708914650882278005145855047522598939
  | 25 => 1275151323609688298007023698921777608544866719562611995647099384712
  | 26 => 1159451558809768649159066117403069810069054793534242754058423673587
  | 27 => 216381143089970779722399407352738634210394256356291020642115445307
  | 28 => 518267698883559424494753933260262964684434714215139418321329516912
  | 29 => 1041962760271985828121267762865520205625575819408432255146797196700
  | 30 => 599120752308451570341873420594321602792667811023593790423300158515
  | 31 => 106739840958979703960245191043689503080477112205030332120794381877
  | 32 => 1179665246972273989850660346316487878412593444641135666244244931300
  | _ => 0

def firstdir (j : Fin 33) (k : ℕ) : K101 := ((firstSeeds j.val / 101^k % 101 : ℕ) : K101)

private theorem firstresponse : ∀ (i j : Fin 33),
    (wire (fun k => (⟨first (1:K101) k, firstdir j k⟩ : Jet K101)) ⟨(i.val:K101),0⟩).slope
       = if i=j then 1 else 0 := by
  have inv5 : (5 : K101)⁻¹=81 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have inv25 : (25 : K101)⁻¹=97 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  simp only [first,div_eq_mul_inv,inv5,inv25]
  decide +kernel

theorem first_directional_basis (i j : Fin 33) :
    (along (first (1:K101)) (firstdir j) (i.val:K101)).derivative.eval 0 =
      if i=j then 1 else 0 := (slope_along ..).trans (firstresponse i j)

private def secondSeeds : ℕ → ℕ
  | 0 => 1174076896933278934845574052456602240142585474381599622092001434535
  | 1 => 102848084016479750590275385038095955547220588852013416282331247594
  | 2 => 596228389779430568456766111143076154879727440617690778317051005381
  | 3 => 1040938088875953728125597379046109979241589904618205815490930157307
  | 4 => 515287732905038141772419511598539732667912473956456092826931164336
  | 5 => 209256141626850990676736396071198236379151484573247984717609507151
  | 6 => 1160752558937038505394984953352673103639007816038428174967360747822
  | 7 => 1273725306188169222752374124931409722724673800849658081674425593692
  | 8 => 915484542180171641891613254015188484119775585453509328708445022441
  | 9 => 362092052941911663886272188582829942072270809598659241899885429931
  | 10 => 298371576683574531694266926668748856395104986530782283968705670064
  | 11 => 821032900904964744266626096764102523700453390595392309074549929741
  | 12 => 326643214610721087534169198445577063530004009470231706908558998718
  | 13 => 270308181975049078331536560005905329768344577902817050284597692276
  | 14 => 946250238805536298437220549020156223585824994991311658493091722636
  | 15 => 1113473391469458646963782842791117752962823681545956418390693295852
  | 16 => 228896711028593926741496087761832996883193253039446633306160548241
  | 17 => 1103687596292306741588719556409341699444490128653367849337989967779
  | 18 => 946588165539277755548483204841084204111198757653743182062606828719
  | 19 => 269073316293141629744856763994915582947973887963452580448418326632
  | 20 => 316409383291857920575328151753914388054076028028097834487718514946
  | 21 => 811857974887919734898881520674059416716629098323348151746532567914
  | 22 => 297049613804068967915196043977518182921430303376021208589765832626
  | 23 => 362508834380955316818015746787690027478089267693666199535787044063
  | 24 => 914974190445669195063395501116401463175807682728288240227218278501
  | 25 => 1277135184122633425341912747079327185008853504917486580486794199407
  | 26 => 1159307025849492021827288533167753526507832879188473455312116076566
  | 27 => 218971635089710708282009482805003773667585622715460083682493810721
  | 28 => 520962962337857586904731248764473891995982847706815533266767474600
  | 29 => 1033547781162068711769191719383227647725851786283066769391497034813
  | 30 => 594553525525800301194812974891023630354099567423540948668539192792
  | 31 => 109591371923465855874562452814377519675371808805003406894290985385
  | 32 => 1176848717174259918281125137722521316312878990523769712443195034142
  | _ => 0

def seconddir (j : Fin 33) (k : ℕ) : K101 := ((secondSeeds j.val / 101^k % 101 : ℕ) : K101)

private theorem secondresponse : ∀ (i j : Fin 33),
    (wire (fun k => (⟨second (1:K101) k, seconddir j k⟩ : Jet K101)) ⟨(i.val:K101),0⟩).slope
       = if i=j then 1 else 0 := by
  have inv5 : (5 : K101)⁻¹=81 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have inv25 : (25 : K101)⁻¹=97 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  simp only [second,div_eq_mul_inv,inv5,inv25]
  decide +kernel

theorem second_directional_basis (i j : Fin 33) :
    (along (second (1:K101)) (seconddir j) (i.val:K101)).derivative.eval 0 =
      if i=j then 1 else 0 := (slope_along ..).trans (secondresponse i j)

end Modular
#print axioms first_directional_basis
#print axioms second_directional_basis
end MF25.FourRealBranches
