import SixthBranchExpressions
import SixthBranchFreeSection
import FirstPeakSixColumn

/-! Exact monic divisions in an algebra with square-zero first coordinate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Head
open MF25.ReflectionSixthPacket MF25.ReflectionSixthPacket.Source.Calc RatJet
set_option maxHeartbeats 3200000
set_option maxRecDepth 44000


def Y : ArrayP := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(65,1)],
  [],
  [],
  [(0,1)]]

theorem topY : top Y 32 := by decide +kernel

def T : ArrayP := [
  [],
  [(524353,9/2), (528385,-12), (1074003969,1), (4398063288385,1), (4398063292417,-3), (8796093284417,-6), (8796093288449,21), (8797166764033,1), (17592186044481,-31/2), (17592186048513,43)],
  [(17039360,1), (4398047035392,-12), (8796109799424,-2), (13194139795456,21), (21990232555520,-1)],
  [(16777281,-1/3), (16781313,1), (68719476737,-1/2), (4398046773313,11), (4398046777345,-30), (4399120252929,1), (13194139533377,-32/3), (13194139537409,30)],
  [],
  [(262209,1), (266241,-2), (1073741825,1/3), (8796093022273,-1), (8796093026305,3)],
  [(16777216,1/3), (4398046773248,-2), (13194139533312,-1/3)],
  [(4398046511169,1), (4398046515201,-2)],
  [(262144,1)],
  [(4097,1)],
  [(4398046511104,1)],
  [],
  [(0,1)]]

theorem topT : top T 12 := by decide +kernel

theorem okT : bounded T=true := by decide +kernel

def M : ArrayP := [
  [(1310720,-1), (34078720,-1/3), (4398064074752,28/3), (4398096842752,4/27), (8796094070784,-65), (8796126838784,-2), (13194156834816,-46/3), (17592186830848,635/3), (17592219598848,-25/9), (21990249594880,64), (26388279590912,-1105/3), (30786342354944,-38/9), (35184372350976,45), (43980465111040,-31/27)],
  [(1048641,-17/2), (1052673,23), (1074528257,-5/3), (1107296257,-1/9), (4398063812673,-18), (4398063816705,49), (8796093808705,206), (8796093812737,-563), (8796126576705,-1), (8796126580737,3), (8797167288321,15), (13194156572737,142/3), (13194156576769,-416/3), (17592186568769,-386), (17592186572801,1128), (17593260048385,-5/3), (21990249332801,-4/3), (21990249336833,5), (26388279328833,-40/3), (26388279332865,53/3), (26389352808449,-11/9), (35184372088897,149/6), (35184372092929,-68)],
  [(17563648,-5/3), (50331648,-1/27), (4398047559680,23), (8796110323712,24), (13194140319744,-649/3), (13194173087744,3), (17592203083776,-221/3), (21990233079808,452), (26388295843840,70/9), (30786325839872,-259/3), (39582418599936,88/27)],
  [(17301569,5), (17305601,-13), (1090781185,2/3), (68720001025,3/2), (4398047297601,-88), (4398047301633,230), (4398080065601,2/3), (4398080069633,-2), (4399120777217,-13), (4466782765057,1), (8796110061633,-37), (8796110065665,104), (8797183541249,-4/3), (8864812761089,-12), (13194140057665,386), (13194140061697,-1070), (13195213537281,52/3), (17592202821697,79/3), (17592202825729,-73), (17660905521153,3/2), (21990232817729,-279), (21990232821761,778), (21991306297345,1/3), (30786325577793,-11), (30786325581825,30)],
  [(1048576,1), (33816576,1/3), (4398063812608,-10), (8796093808640,74), (8796126576640,-2/3), (13194156572672,70/3), (17592186568704,-179), (21990249332736,-20/3), (26388279328768,226/3), (35184372088832,-11/3)],
  [(786497,5), (790529,-14), (33554497,-1/9), (33558529,1/3), (1074266113,1), (68736253953,-1/3), (4398063550529,28/3), (4398063554561,-26), (4466766249985,5), (8796093546561,-221/2), (8796093550593,303), (8797167026177,-3), (13194156310593,-109/9), (13194156314625,97/3), (13262859010049,-5/3), (17592186306625,407/3), (17592186310657,-367), (17593259786241,-2/3), (26388279066689,211/18), (26388279070721,-98/3)],
  [(17301504,1), (4398047297536,-14), (4398080065536,-1/3), (8796110061568,1), (13194140057600,33), (17592202821632,5), (21990232817664,-57), (30786325577728,10/3)],
  [(17039425,-1/3), (17043457,2/3), (1090519041,2/9), (68719738881,-1), (4398047035457,23), (4398047039489,-58), (4399120515073,2/3), (8796109799489,4/3), (8796109803521,-3), (8864812498945,3/2), (13194139795521,-122/3), (13194139799553,322/3), (13195213275137,1/9), (21990232555585,-13/3), (21990232559617,12)],
  [(786432,-1), (33554432,1/9), (4398063550464,-4/3), (8796093546496,-2), (13194156310528,-26/9), (17592186306560,97/3), (26388279066624,-20/9)],
  [(524353,-3/2), (528385,5), (1074003969,-1/3), (4398063288385,-1/3), (4398063292417,5/3), (4466765987841,-1), (8796093284417,6), (8796093288449,-25), (17592186044481,5/6), (17592186048513,-5/3)],
  [(17039360,-1/3), (4398047035392,5), (8796109799424,1), (13194139795456,-35/3), (21990232555520,1)],
  [(16781313,-1/3), (68719476737,1/2), (4398046773313,-3), (4398046777345,12), (4399120252929,-1/3), (13194139533377,5), (13194139537409,-44/3)],
  [(524288,1), (4398063288320,2/3), (8796093284352,-7), (17592186044416,1/3)],
  [(262209,-2), (266241,4), (1073741825,-1/3), (8796093022273,4), (8796093026305,-10)],
  [(16777216,-1/3), (4398046773248,4), (13194139533312,-2/3)],
  [(4398046511169,-2), (4398046515201,4)],
  [(262144,-1), (8796093022208,1)],
  [(65,1), (4097,-1)],
  [(4398046511104,-1)],
  [],
  [(0,1)]]

theorem okM : bounded M=true := by decide +kernel

def V : ArrayP := [
  [(524288,3), (4398063288320,2), (8796093284352,-24), (17592186044416,3)],
  [(262209,-4), (266241,10), (1073741825,-2/3), (8796093022273,11), (8796093026305,-30)],
  [(16777216,-2/3), (4398046773248,10), (13194139533312,-10/3)],
  [(4398046511169,-4), (4398046515201,10)],
  [(262144,-2), (8796093022208,3)],
  [(65,1), (4097,-2)],
  [(4398046511104,-2)],
  [],
  [(0,1)]]

theorem topV : top V 8 := by decide +kernel

theorem okV : bounded V=true := by decide +kernel

def W : ArrayP := [
  [(262144,3), (8796093022208,3)],
  [(65,-1), (4097,3)],
  [(4398046511104,3)],
  [],
  [(0,1)]]

theorem okW : bounded W=true := by decide +kernel

theorem div0 : check 1 12 Y T M=true := by decide +kernel

theorem div1 : check 1 12 M T V=true := by decide +kernel

theorem div2 : check 1 8 T V W=true := by decide +kernel

#print axioms topY
#print axioms topT
#print axioms okT
#print axioms okM
#print axioms topV
#print axioms okV
#print axioms okW
#print axioms div0
#print axioms div1
#print axioms div2
end MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Head

/-! Verify the first odd section over arbitrary square-zero inputs. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Head
open Polynomial OrderedB BRowBridge MultiplicationBudget.BReflection.GeometricMass.Peak.Direction
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 44000

def L (j : ℕ) := Expr.lit (diff 1 T V W j)
def P (j : ℕ) := Expr.lit (diff 1 M T V j)
def raw {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : RowInput R :=
  ⟨x 7,x 0*x 2,x 3,x 4,x 0*x 5,0,0,0,0,0,0⟩

variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (x : ℕ → R) (hx : x 0^(1+1)=0)

include hx

omit [Nontrivial R] in
theorem target : poly x Y=X^32+C (x 0*x 1)*X^29 := by
  have z : value x []=0 := rfl
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have e := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (.lit [(65,1)]) (eps*letter 0)=true)
  rw [Expr.read_mul,eps_read,letter_read x (by decide : 0<42)] at e
  change value x [(65,1)]=x 0*x (0+1) at e
  simp only [poly,Y,List.map_cons,List.map_nil,slotPoly,z,o,e,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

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

theorem prefix_eq : prefixT (poly x Y) (raw x) (x 0*x 6)=poly x T := by
  have z (p : Expr) (hp : Expr.agrees 1 p zro=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (zero_read _)
  have b (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (letter i)=true) :
      p.read x=x (i+1) := (Expr.eq_of_agrees x hx hp).trans (letter_read _ hi)
  have w (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (eps*letter i)=true) :
      p.read x=x 0*x (i+1) := by
    rw [Expr.eq_of_agrees x hx hp,Expr.read_mul,eps_read,letter_read x hi]
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read];exact b (slot T 10) 6 (by decide) (by decide +kernel)
  · rw [←slot_read];exact w (slot T 9) 1 (by decide) (by decide +kernel)
  · rw [←slot_read];exact b (slot T 8) 2 (by decide) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx];exact b (L 6) 3 (by decide) (by decide +kernel)
  · rw [←readL x hx];exact w (L 5) 4 (by decide) (by decide +kernel)
  · rw [←readP x hx];exact w (P 11) 5 (by decide) (by decide +kernel)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,v_eq x hx,←slot_read]
    have e := Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 1 (P 9) (slot V 6*(eps*letter 5))=true)
    rw [Expr.read_mul,Expr.read_mul,eps_read,letter_read x (by decide : 5<42)] at e
    exact e


def Lmb := num 3*letter 0-num 8*letter 1
def D := letter 2
def A := letter 6

theorem high :
    let a := x 7
    let d := x 3
    let u := x 1
    let l := 3*x 1-8*x 2
    let b := trial (X^32+C (x 0*x 1)*X^29) (raw x) (x 0*x 6)
    b.H=x 0*(-5*a*l) ∧
      2*b.J+x 0*x 6=x 0*(5*a*(a*a*u+(6*d-5*a*a)*l)) ∧
      6*b.N=x 0*(-3*(10*d-a*a)*a*a*a*u-
        3*(30*d*d-50*a*a*d-3*a*a*a*a)*a*l-4*x 4*x 5) := by
  have h := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+
      num 2*slot W 2*slot W 1) (eps*((zro-num 5)*A*Lmb))=true)
  have j := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (num 2*(L 3-slot W 2*(eps*letter 4)-slot W 1*letter 3)+eps*letter 5)
      (eps*(num 5*A*(A*A*letter 0+(num 6*D-num 5*A*A)*Lmb)))=true)
  have n := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (num 6*(slot V 4*(eps*letter 5)-P 7))
      (eps*((zro-num 3)*(num 10*D-A*A)*A*A*A*letter 0-
        num 3*(num 30*D*D-num 50*A*A*D-num 3*A*A*A*A)*A*Lmb-num 4*letter 3*letter 4))=true)
  simp only [Lmb,D,A,Expr.read_add,Expr.read_mul,Expr.read_sub,num_read,slot_read,zero_read,
    eps_read,letter_read x (by decide : 0<42),letter_read x (by decide : 1<42),
    letter_read x (by decide : 2<42),letter_read x (by decide : 3<42),
    letter_read x (by decide : 4<42),letter_read x (by decide : 5<42),
    letter_read x (by decide : 6<42),map_ofNat,zero_sub,←v_eq x hx,←w_eq x hx,
    readL x hx,readP x hx] at h j n
  dsimp only
  rw [←target x hx,trial,prefix_eq x hx]
  exact ⟨h,j,n⟩

#print axioms high
#print axioms target
#print axioms v_eq
#print axioms w_eq
#print axioms prefix_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Tenth.Head
