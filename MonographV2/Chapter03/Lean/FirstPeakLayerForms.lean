import FirstPeakLayerAtoms

/-! Triangular correction of the seventh slot precedes extraction of its order-four odd term. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
open MF25.ReflectionSixthPacket Source.Calc RatJet
open MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 7000000
set_option maxRecDepth 40000


def exprHead0 := num (-18)*(entry 0 0)*(entry 2 0)*(entry 2 0) +
    num (4)*(entry 4 0) +
    num (-18)*(entry 0 0)*(entry 2 0)*(entry 5 0) +
    num (-3)*(entry 0 0)*(entry 5 0)*(entry 5 0) +
    num (12)*(entry 2 0)*(entry 2 0)*(entry 10 0) +
    num (12)*(entry 2 0)*(entry 5 0)*(entry 10 0) +
    num (2)*(entry 5 0)*(entry 5 0)*(entry 10 0) +
    num (-6)*(entry 2 0)*(entry 2 0)*(entry 11 0) +
    num (-6)*(entry 2 0)*(entry 5 0)*(entry 11 0) +
    num (-1)*(entry 5 0)*(entry 5 0)*(entry 11 0)
def error0 : RP := []
theorem shape0 : Expr.agrees 7 (num 6*(J 7))
    (zz 7*(exprHead0 + zz 1*Expr.lit error0))=true := by decide +kernel

def exprHead1 := num (-1)*(entry 0 0) +
    num (6)*(entry 2 0)*(entry 2 0) +
    num (15)*(entry 2 0)*(entry 5 0) +
    num (-3)*(entry 3 0)*(entry 5 0) +
    num (5)*(entry 5 0)*(entry 5 0) +
    num (3)*(entry 7 0)
def error1 : RP := [(262274,-18), (786498,-120), (68719476866,-45), (68720001090,-180), (137439215682,-120), (206158430274,-24), (73786976294838468674,12), (73786976294838992898,45), (73786976363557683266,30), (73786976363558207490,135/2), (73786976432277422082,45), (73786976500996636674,9), (147573952658395889666,-3), (302231454903657293938690,-6), (302231454903726013153282,-6)]
theorem shape1 : Expr.agrees 7 (num 3*(J 6))
    (zz 2*(exprHead1 + zz 1*Expr.lit error1))=true := by decide +kernel

def exprHead2 := num (50)*(entry 1 0) +
    num (-60)*(entry 0 0)*(entry 2 0) +
    num (-30)*(entry 2 0)*(entry 2 0)*(entry 2 0) +
    num (-30)*(entry 0 0)*(entry 5 0) +
    num (-45)*(entry 2 0)*(entry 2 0)*(entry 5 0) +
    num (-30)*(entry 2 0)*(entry 5 0)*(entry 5 0) +
    num (-6)*(entry 5 0)*(entry 5 0)*(entry 5 0) +
    num (-30)*(entry 5 0)*(entry 9 0) +
    num (40)*(entry 2 0)*(entry 10 0) +
    num (20)*(entry 5 0)*(entry 10 0) +
    num (-20)*(entry 2 0)*(entry 11 0) +
    num (-10)*(entry 5 0)*(entry 11 0)
def error2 : RP := []
theorem shape2 : Expr.agrees 7 (num 30*(J 5))
    (zz 6*(exprHead2 + zz 1*Expr.lit error2))=true := by decide +kernel

def exprHead3 := num (-18)*(entry 0 0) +
    num (-27)*(entry 2 0)*(entry 2 0) +
    num (9)*(entry 7 0) +
    num (10)*(entry 10 0) +
    num (-5)*(entry 11 0)
def error3 : RP := []
theorem shape3 : Expr.agrees 7 (num 45*(J 3))
    (zz 5*(exprHead3 + zz 1*Expr.lit error3))=true := by decide +kernel

def exprHead4 := num (-10)*(entry 1 0) +
    num (18)*(entry 0 0)*(entry 2 0) +
    num (18)*(entry 2 0)*(entry 2 0)*(entry 2 0) +
    num (9)*(entry 0 0)*(entry 5 0) +
    num (-54)*(entry 0 0)*(entry 5 0)*(entry 8 0) +
    num (108)*(entry 3 0)*(entry 9 0) +
    num (-12)*(entry 2 0)*(entry 10 0) +
    num (-6)*(entry 5 0)*(entry 10 0) +
    num (36)*(entry 5 0)*(entry 8 0)*(entry 10 0) +
    num (6)*(entry 2 0)*(entry 11 0) +
    num (3)*(entry 5 0)*(entry 11 0) +
    num (-18)*(entry 5 0)*(entry 8 0)*(entry 11 0)
def error4 : RP := []
theorem shape4 : Expr.agrees 7 (num 54*(R 11))
    (zz 6*(exprHead4 + zz 1*Expr.lit error4))=true := by decide +kernel

def exprHead5 := num (-5)*(entry 2 0) +
    num (-9)*(entry 3 0) +
    num (54)*(entry 3 0)*(entry 8 0)
def error5 : RP := [(130,8), (262149,-6/5), (262341,-327), (524354,189), (786565,-2538), (1048578,63), (1310789,-864), (16777413,162), (17039426,162), (17301637,-486), (17563650,108), (33554498,-81), (4398046511170,9), (4398046773381,162), (4398047035394,-54), (4398047297605,1080), (8796093022210,-27), (73786976294838206530,-5), (73786976294838468741,243), (73786976294838730754,-135/2), (73786976294838992965,1737), (73786976294839517189,324), (73786976294854983813,-216), (73786976294855245826,-54), (73786976294855508037,243), (73786976294871760898,27), (73786980692884979781,-108), (73786980692885504005,-405), (147573952589677199365,-270), (147573952589693190213,108), (221360928884514881541,-15), (221360928884531396613,-18), (302231454903657293676546,2), (302231454903657293938757,-144), (302231454903657294462981,-81), (302231454903657310453829,-54), (302231454903657310978053,-81), (302231454908055340449797,54), (302305241879952132145157,48), (302305241879952148660229,18), (1237940039285380274899386373,3)]
theorem shape5 : Expr.agrees 7 (num 27*(R 10))
    (zz 1*(exprHead5 + zz 1*Expr.lit error5))=true := by decide +kernel

def exprHead6 := num (30)*(entry 0 0) +
    num (135)*(entry 2 0)*(entry 2 0) +
    num (-162)*(entry 3 0)*(entry 3 0) +
    num (-270)*(entry 9 0) +
    num (1620)*(entry 8 0)*(entry 9 0) +
    num (-20)*(entry 10 0) +
    num (10)*(entry 11 0)
def error6 : RP := []
theorem shape6 : Expr.agrees 7 (num 810*(delta9))
    (zz 5*(exprHead6 + zz 1*Expr.lit error6))=true := by decide +kernel

def exprHead7 := num (-42)*(entry 0 0)*(entry 0 0) +
    num (-1200)*(entry 1 0)*(entry 2 0) +
    num (1269)*(entry 0 0)*(entry 2 0)*(entry 2 0) +
    num (918)*(entry 2 0)*(entry 2 0)*(entry 2 0)*(entry 2 0) +
    num (-1350)*(entry 1 0)*(entry 3 0) +
    num (1620)*(entry 0 0)*(entry 2 0)*(entry 3 0) +
    num (810)*(entry 2 0)*(entry 2 0)*(entry 2 0)*(entry 3 0) +
    num (40)*(entry 4 0) +
    num (675)*(entry 0 0)*(entry 2 0)*(entry 5 0) +
    num (810)*(entry 0 0)*(entry 3 0)*(entry 5 0) +
    num (324)*(entry 0 0)*(entry 6 0) +
    num (486)*(entry 2 0)*(entry 2 0)*(entry 6 0) +
    num (-162)*(entry 6 0)*(entry 6 0) +
    num (2430)*(entry 0 0)*(entry 2 0)*(entry 2 0)*(entry 8 0) +
    num (-540)*(entry 4 0)*(entry 8 0) +
    num (270)*(entry 0 0)*(entry 9 0) +
    num (-1620)*(entry 2 0)*(entry 2 0)*(entry 9 0) +
    num (-1620)*(entry 6 0)*(entry 9 0) +
    num (20)*(entry 0 0)*(entry 10 0) +
    num (-900)*(entry 2 0)*(entry 2 0)*(entry 10 0) +
    num (-1080)*(entry 2 0)*(entry 3 0)*(entry 10 0) +
    num (-450)*(entry 2 0)*(entry 5 0)*(entry 10 0) +
    num (-540)*(entry 3 0)*(entry 5 0)*(entry 10 0) +
    num (-180)*(entry 6 0)*(entry 10 0) +
    num (-1620)*(entry 2 0)*(entry 2 0)*(entry 8 0)*(entry 10 0) +
    num (10)*(entry 10 0)*(entry 10 0) +
    num (-10)*(entry 0 0)*(entry 11 0) +
    num (450)*(entry 2 0)*(entry 2 0)*(entry 11 0) +
    num (540)*(entry 2 0)*(entry 3 0)*(entry 11 0) +
    num (225)*(entry 2 0)*(entry 5 0)*(entry 11 0) +
    num (270)*(entry 3 0)*(entry 5 0)*(entry 11 0) +
    num (90)*(entry 6 0)*(entry 11 0) +
    num (810)*(entry 2 0)*(entry 2 0)*(entry 8 0)*(entry 11 0) +
    num (-10)*(entry 10 0)*(entry 11 0) +
    num (-8)*(entry 12 0) +
    num (10)*(entry 13 0)
def error7 : RP := []
theorem shape7 : Expr.agrees 7 (num 810*(delta7))
    (zz 7*(exprHead7 + zz 1*Expr.lit error7))=true := by decide +kernel

def exprHead8 := num (-2)*(entry 0 0) +
    num (-18)*(entry 2 0)*(entry 2 0) +
    num (-81)*(entry 2 0)*(entry 3 0) +
    num (-81)*(entry 3 0)*(entry 3 0) +
    num (12)*(entry 6 0) +
    num (27)*(entry 0 0)*(entry 8 0) +
    num (-162)*(entry 2 0)*(entry 2 0)*(entry 8 0) +
    num (-324)*(entry 2 0)*(entry 3 0)*(entry 8 0) +
    num (-162)*(entry 6 0)*(entry 8 0)
def error8 : RP := [(262274,204), (786498,810), (1310722,-54), (16777346,324), (17301570,1944), (17825794,-81), (33816642,486), (4398046773314,-324), (4398047297538,-216), (4398063288386,-324), (4398063812610,-486), (8796093284354,-486), (8796109799426,-243), (18014398509744258,486), (18014398510268482,3240), (18014398526259330,-162), (73786976294838468674,-123), (73786976294838992898,-621/2), (73786976294854983746,-216), (73786976294855507970,-729), (73786976294872023042,-162), (73786980692884979714,162), (73786980692901494786,162), (73804990693347950658,-324), (73804990693348474882,-1215), (73804990693364465730,324), (147573952589676675074,15), (147573952589693190146,27), (147591966988202672130,-162), (302231454903657293938690,9), (302231454903657310453762,27), (302231472918055803420674,162), (302231472918055819935746,162)]
theorem shape8 : Expr.agrees 7 (num 81*(R 6))
    (zz 2*(exprHead8 + zz 1*Expr.lit error8))=true := by decide +kernel

def exprHead9 := num (50)*(entry 1 0) +
    num (90)*(entry 0 0)*(entry 2 0) +
    num (405)*(entry 2 0)*(entry 2 0)*(entry 2 0) +
    num (162)*(entry 0 0)*(entry 3 0) +
    num (810)*(entry 2 0)*(entry 2 0)*(entry 3 0) +
    num (324)*(entry 2 0)*(entry 3 0)*(entry 3 0) +
    num (-15)*(entry 0 0)*(entry 5 0) +
    num (-1350)*(entry 1 0)*(entry 8 0) +
    num (1620)*(entry 0 0)*(entry 2 0)*(entry 8 0) +
    num (810)*(entry 2 0)*(entry 2 0)*(entry 2 0)*(entry 8 0) +
    num (648)*(entry 0 0)*(entry 3 0)*(entry 8 0) +
    num (540)*(entry 0 0)*(entry 5 0)*(entry 8 0) +
    num (-810)*(entry 2 0)*(entry 9 0) +
    num (-1080)*(entry 3 0)*(entry 9 0) +
    num (-3240)*(entry 2 0)*(entry 8 0)*(entry 9 0) +
    num (-30)*(entry 2 0)*(entry 10 0) +
    num (-54)*(entry 3 0)*(entry 10 0) +
    num (10)*(entry 5 0)*(entry 10 0) +
    num (-1080)*(entry 2 0)*(entry 8 0)*(entry 10 0) +
    num (-756)*(entry 3 0)*(entry 8 0)*(entry 10 0) +
    num (-360)*(entry 5 0)*(entry 8 0)*(entry 10 0) +
    num (-5)*(entry 5 0)*(entry 11 0) +
    num (540)*(entry 2 0)*(entry 8 0)*(entry 11 0) +
    num (540)*(entry 3 0)*(entry 8 0)*(entry 11 0) +
    num (180)*(entry 5 0)*(entry 8 0)*(entry 11 0)
def error9 : RP := []
theorem shape9 : Expr.agrees 7 (num 810*(R 5))
    (zz 6*(exprHead9 + zz 1*Expr.lit error9))=true := by decide +kernel

def exprHead10 := num (-42)*(entry 0 0) +
    num (27)*(entry 2 0)*(entry 2 0) +
    num (-162)*(entry 3 0)*(entry 3 0) +
    num (72)*(entry 6 0) +
    num (972)*(entry 0 0)*(entry 8 0) +
    num (1458)*(entry 2 0)*(entry 2 0)*(entry 8 0) +
    num (-972)*(entry 6 0)*(entry 8 0) +
    num (90)*(entry 9 0) +
    num (-3240)*(entry 8 0)*(entry 9 0) +
    num (20)*(entry 10 0) +
    num (-540)*(entry 8 0)*(entry 10 0) +
    num (-10)*(entry 11 0) +
    num (270)*(entry 8 0)*(entry 11 0)
def error10 : RP := []
theorem shape10 : Expr.agrees 7 (num 2430*(R 3))
    (zz 5*(exprHead10 + zz 1*Expr.lit error10))=true := by decide +kernel

#print axioms shape0
#print axioms shape1
#print axioms shape2
#print axioms shape3
#print axioms shape4
#print axioms shape5
#print axioms shape6
#print axioms shape7
#print axioms shape8
#print axioms shape9
#print axioms shape10
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.FiniteLayer
