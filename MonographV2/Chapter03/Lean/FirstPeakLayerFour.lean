import FirstPeakInteger
import SixthRatJetLiteral
import SixthBranchExpressions

/-! A homogeneous integer identity on four equations, retaining the scale s. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000


open Integer
def sym (i : ℕ) : Expr := .lit (atom i 0)
def integerLead : ℤ := -12237012526383384332978588835452221404360000

def row0 : IP := [(192,13122), (4224,-46170), (8256,14850), (12288,-1575), (262208,40500), (266240,-2250), (16777408,-236196), (16781440,736290), (16785472,-206550), (16789504,20250), (33554624,1417176), (33558656,-3936600), (33562688,656100), (50331840,-2834352), (50335872,7085880)]
def multiplier0 : IP := [(256,933972807318211063919852303562601798005), (4288,-992009712210699714482070262973080938375), (8320,108932548460745371851728169392274099875), (12352,9684288738768658535530493556261133750), (16384,-284644052304579944100742560027706250), (262272,1343920659904995462323868575425628218500), (266304,78096962042712056947754845799321868750), (270336,8100238511725057988880780256675306250), (524288,52986921108749867387326385428563562500), (16777472,17593434818028630987591110921778538975140), (16781504,5874270973032487608961431298809286423050), (16785536,346669563323083213620337061850929196750), (16789568,22360031037703496026013819379198750000), (17039488,-12169008792534942258368072668272774801000), (17043520,-75475559836092318306463055895013800000), (33554688,-39604821133231278507547075207732546719420), (33558720,-7769382949511907354450476523226568838600), (33562752,-101892005778724629713725125458268630000), (50331904,-116461262868637461902691396205395114810000)]
theorem profiles0 : safe row0=true ∧ safe multiplier0=true := by decide +kernel

def expr0 := num (13122)*sym 0*sym 0*sym 0 +
    num (-46170)*sym 0*sym 0*sym 1 +
    num (14850)*sym 0*sym 1*sym 1 +
    num (-1575)*sym 1*sym 1*sym 1 +
    num (-236196)*sym 0*sym 0*sym 0*sym 3 +
    num (736290)*sym 0*sym 0*sym 1*sym 3 +
    num (-206550)*sym 0*sym 1*sym 1*sym 3 +
    num (20250)*sym 1*sym 1*sym 1*sym 3 +
    num (1417176)*sym 0*sym 0*sym 0*sym 3*sym 3 +
    num (-3936600)*sym 0*sym 0*sym 1*sym 3*sym 3 +
    num (656100)*sym 0*sym 1*sym 1*sym 3*sym 3 +
    num (-2834352)*sym 0*sym 0*sym 0*sym 3*sym 3*sym 3 +
    num (7085880)*sym 0*sym 0*sym 1*sym 3*sym 3*sym 3 +
    num (40500)*sym 0*sym 2 +
    num (-2250)*sym 1*sym 2
theorem matches0 : Expr.agrees 0 (.lit (Integer.rat row0)) expr0=true := by decide +kernel

def poly0 {K : Type} [Field K] (s x r c : K) :=
    (13122)*s*s*s +
    (-46170)*s*s*x +
    (14850)*s*x*x +
    (-1575)*x*x*x +
    (-236196)*s*s*s*c +
    (736290)*s*s*x*c +
    (-206550)*s*x*x*c +
    (20250)*x*x*x*c +
    (1417176)*s*s*s*c*c +
    (-3936600)*s*s*x*c*c +
    (656100)*s*x*x*c*c +
    (-2834352)*s*s*s*c*c*c +
    (7085880)*s*s*x*c*c*c +
    (40500)*s*r +
    (-2250)*x*r

def row1 : IP := [(128,-405), (4160,4500), (8192,-750), (262144,-6750), (16777344,-43740), (16781376,-24300), (17039360,40500), (33554560,131220)]
def multiplier1 : IP := [(320,3706536556225376206296914378625308953290), (4352,-10048427389466520941900080949204244652110), (8384,2564097187883095591686967046478167165850), (12416,-182635625750403159863236718788786640175), (16448,-6041471421806613186418223996499984375), (20480,-948484902197101761187430456078179375), (262336,8467330882910206447573706279890898370000), (266368,-98948211344208011604621443134576607250), (270400,92600734792453200179626942934687591250), (274432,-7472584017318382185706204315834012500), (524352,354255415412784827675267834008110675000), (528384,-22708680475178514594568450897955812500), (16777536,-28688177534019183551007837503308420101720), (16781568,126665662372462751888138069034138932492940), (16785600,-26746196617084826079054374423639925442050), (16789632,1627399150561852258130681434849104227100), (16793664,108793173623961393527373546431614863750), (17039552,26261687406770391460333022844880541454000), (17043584,2620628742361566213568465463417909107500), (17047616,-167488255097933070595659822302011582500), (17301568,-981014996527711830485357078791691100000), (33554752,-14493760514285393374513166959209952708680), (33558784,-321572018016714702308277236263949623223880), (33562816,37692309093956942524904955782973735227700), (33566848,2107681095404933004552321590676410004000), (33820800,-10594961962499287769241856450950263880000), (50331968,7098348318689266582460529818287725556707360), (67109184,-7043577178295193695874775642502296543708800)]
theorem profiles1 : safe row1=true ∧ safe multiplier1=true := by decide +kernel

def expr1 := num (-405)*sym 0*sym 0 +
    num (4500)*sym 0*sym 1 +
    num (-750)*sym 1*sym 1 +
    num (-43740)*sym 0*sym 0*sym 3 +
    num (-24300)*sym 0*sym 1*sym 3 +
    num (131220)*sym 0*sym 0*sym 3*sym 3 +
    num (-6750)*sym 2 +
    num (40500)*sym 3*sym 2
theorem matches1 : Expr.agrees 0 (.lit (Integer.rat row1)) expr1=true := by decide +kernel

def poly1 {K : Type} [Field K] (s x r c : K) :=
    (-405)*s*s +
    (4500)*s*x +
    (-750)*x*x +
    (-43740)*s*s*c +
    (-24300)*s*x*c +
    (131220)*s*s*c*c +
    (-6750)*r +
    (40500)*c*r

def row2 : IP := [(192,13851), (4224,-16200), (8256,3600), (12288,-225), (262208,9450), (266240,750), (16777408,-424278), (16781440,394875), (16785472,-64800), (16789504,2700), (17039424,-72900), (17043456,-20250), (33554624,3070548), (33558656,-1443420), (33816640,-874800), (50331840,-6141096), (50335872,-1180980)]
def multiplier2 : IP := [(256,-4192914371490547298279288052595127367930), (4288,-867016181105176841435175543327371528250), (8320,239614709425757658995532845009693813250), (12352,-33275398024548241700786693452835355000), (16384,7569560158392838198189483632651937500), (262272,1649100484890961218664968952618207155000), (266304,-161397667177011107926059368150942962500), (270336,31986104947398832457362389890773987500), (524288,-45417360950357029189136901795911625000), (16777472,-53869426624831659247218960578098862301240), (16781504,22012891878276427143644337840545615960700), (16785536,-3944266572261985991317206201723050029500), (16789568,77553516349151737426235624353932150000), (33554688,327255221635650517388345502275643357926520), (33558720,-94090611556607113251720156969282415017600), (33562752,-611352034672347778282350752749611780000), (50331904,-251556327796256917709813415803653447989600)]
theorem profiles2 : safe row2=true ∧ safe multiplier2=true := by decide +kernel

def expr2 := num (13851)*sym 0*sym 0*sym 0 +
    num (-16200)*sym 0*sym 0*sym 1 +
    num (3600)*sym 0*sym 1*sym 1 +
    num (-225)*sym 1*sym 1*sym 1 +
    num (-424278)*sym 0*sym 0*sym 0*sym 3 +
    num (394875)*sym 0*sym 0*sym 1*sym 3 +
    num (-64800)*sym 0*sym 1*sym 1*sym 3 +
    num (2700)*sym 1*sym 1*sym 1*sym 3 +
    num (3070548)*sym 0*sym 0*sym 0*sym 3*sym 3 +
    num (-1443420)*sym 0*sym 0*sym 1*sym 3*sym 3 +
    num (-6141096)*sym 0*sym 0*sym 0*sym 3*sym 3*sym 3 +
    num (-1180980)*sym 0*sym 0*sym 1*sym 3*sym 3*sym 3 +
    num (9450)*sym 0*sym 2 +
    num (750)*sym 1*sym 2 +
    num (-72900)*sym 0*sym 3*sym 2 +
    num (-20250)*sym 1*sym 3*sym 2 +
    num (-874800)*sym 0*sym 3*sym 3*sym 2
theorem matches2 : Expr.agrees 0 (.lit (Integer.rat row2)) expr2=true := by decide +kernel

def poly2 {K : Type} [Field K] (s x r c : K) :=
    (13851)*s*s*s +
    (-16200)*s*s*x +
    (3600)*s*x*x +
    (-225)*x*x*x +
    (-424278)*s*s*s*c +
    (394875)*s*s*x*c +
    (-64800)*s*x*x*c +
    (2700)*x*x*x*c +
    (3070548)*s*s*s*c*c +
    (-1443420)*s*s*x*c*c +
    (-6141096)*s*s*s*c*c*c +
    (-1180980)*s*s*x*c*c*c +
    (9450)*s*r +
    (750)*x*r +
    (-72900)*s*c*r +
    (-20250)*x*c*r +
    (-874800)*s*c*c*r

def row3 : IP := [(128,1485), (4160,-1500), (8192,250), (262144,750), (16777344,-58320), (16781376,48600), (16785408,-6750), (17039360,-27000), (33554560,393660), (33558592,-218700)]
def multiplier3 : IP := [(320,23625993643618786584701534260631432391582), (4352,10042065409785582922864721042094270692280), (8384,-3486320878454341368652478336519963173050), (12416,495942953842072722523009356569949982650), (16448,-49038983329027325307249900089875612500), (20480,2173891906443395446973565772977656250), (262336,-18821939442366395522634115961689040403000), (266368,1250094429477804946390232702761210419000), (270400,-251727424933186451543192169845475802500), (524352,899263746817069177944910655559050175000), (16777536,326799219092461407268279638099153157391544), (16781568,-214117952387762596741479977240815646941800), (16785600,42298504380946031289864777856996230434400), (16789632,-1362269234774428696300533114960621683100), (33554752,-2121906442005122914395168634158940403872344), (33558784,925003108088869171597154773106371261362720), (50331968,3694921856255328132552087139206477205120128), (67109184,-2414940746844066410014208791715073100700160)]
theorem profiles3 : safe row3=true ∧ safe multiplier3=true := by decide +kernel

def expr3 := num (1485)*sym 0*sym 0 +
    num (-1500)*sym 0*sym 1 +
    num (250)*sym 1*sym 1 +
    num (-58320)*sym 0*sym 0*sym 3 +
    num (48600)*sym 0*sym 1*sym 3 +
    num (-6750)*sym 1*sym 1*sym 3 +
    num (393660)*sym 0*sym 0*sym 3*sym 3 +
    num (-218700)*sym 0*sym 1*sym 3*sym 3 +
    num (750)*sym 2 +
    num (-27000)*sym 3*sym 2
theorem matches3 : Expr.agrees 0 (.lit (Integer.rat row3)) expr3=true := by decide +kernel

def poly3 {K : Type} [Field K] (s x r c : K) :=
    (1485)*s*s +
    (-1500)*s*x +
    (250)*x*x +
    (-58320)*s*s*c +
    (48600)*s*x*c +
    (-6750)*x*x*c +
    (393660)*s*s*c*c +
    (-218700)*s*x*c*c +
    (750)*r +
    (-27000)*c*r


def pairs : List (IP × IP) :=
  [(row0,multiplier0),(row1,multiplier1),(row2,multiplier2),(row3,multiplier3)]

theorem combined : collect 8 (blocks pairs)=[(7*64^1,integerLead)] := by decide +kernel

variable {K : Type} [Field K] [CharZero K]

theorem no_shift (s x r c : K)
    (a : poly0 s x r c=0) (b : poly1 s x r c=0)
    (d : poly2 s x r c=0) (f : poly3 s x r c=0) : s=0 := by
  let w : ℕ → K
    | 1 => s
    | 2 => x
    | 3 => r
    | 4 => c
    | _ => 0
  have nil : w 0^(0+1)=0 := by rw [pow_one];rfl
  have v (i : ℕ) (hi : i<42) : (sym i).read w=w (i+1) := by
    change value w (atom i 0)=_
    rw [value_atom _ hi (by decide),pow_zero,one_mul]
  have v0 : (sym 0).read w=s := v 0 (by decide)
  have v1 : (sym 1).read w=x := v 1 (by decide)
  have v2 : (sym 2).read w=r := v 2 (by decide)
  have v3 : (sym 3).read w=c := v 3 (by decide)
  have one (p : IP) (t : Expr) (e : Expr.agrees 0 (.lit (Integer.rat p)) t=true)
      (h : t.read w=0) : Integer.read w p=0 := by
    rw [←read_rat]
    exact (Expr.eq_of_agrees w nil e).trans h
  have z : zeroProduct w pairs := by
    intro k hk
    simp only [pairs,List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl|rfl|rfl|rfl
    · refine ⟨profiles0.1,profiles0.2,one _ _ matches0 ?_⟩
      simp only [expr0,Expr.read_mul,Expr.read_add,v0,v1,v2,v3,num_read]
      norm_num [poly0] at a ⊢
      exact a
    · refine ⟨profiles1.1,profiles1.2,one _ _ matches1 ?_⟩
      simp only [expr1,Expr.read_mul,Expr.read_add,v0,v1,v2,v3,num_read]
      norm_num [poly1] at b ⊢
      exact b
    · refine ⟨profiles2.1,profiles2.2,one _ _ matches2 ?_⟩
      simp only [expr2,Expr.read_mul,Expr.read_add,v0,v1,v2,v3,num_read]
      norm_num [poly2] at d ⊢
      exact d
    · refine ⟨profiles3.1,profiles3.2,one _ _ matches3 ?_⟩
      simp only [expr3,Expr.read_mul,Expr.read_add,v0,v1,v2,v3,num_read]
      norm_num [poly3] at f ⊢
      exact f

  have e := ideal w z combined
  rw [evalMKey_single w 7 (by decide) 43 0 1 (by decide)] at e
  have n : (integerLead:K)≠0 := Int.cast_ne_zero.mpr (by decide +kernel)
  exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp e).resolve_left n)

#print axioms combined
#print axioms matches0
#print axioms matches1
#print axioms matches2
#print axioms matches3
#print axioms no_shift
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
