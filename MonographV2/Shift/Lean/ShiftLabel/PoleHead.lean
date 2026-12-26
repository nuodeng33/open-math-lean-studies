import ShiftLabel.Group0
import ShiftLabel.Group10
import ShiftLabel.Cross

namespace MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 120000

/-- Weight in A, B, F, G, X, t, u, c, L, R. -/
def poleWeight (m : ℕ) : ℕ :=
  2 * ((m / 1) % 64) +
  2 * ((m / 64) % 64) +
  2 * ((m / 4096) % 64) +
  3 * ((m / 262144) % 64) +
  2 * ((m / 16777216) % 64) +
  1 * ((m / 1073741824) % 64) +
  2 * ((m / 4398046511104) % 64) +
  2 * ((m / 281474976710656) % 64) +
  3 * ((m / 18014398509481984) % 64)

def weightOk (k : ℕ) : RP → Bool
  | [] => true
  | (m,_)::p => Nat.ble (poleWeight m) k && weightOk k p

/-- Keep the terms at the weight bound and put t = 1. -/
def poleHead (k : ℕ) : RP → RP
  | [] => []
  | (m,c)::p =>
    if Nat.beq (poleWeight m) k then
      mergeRat [(m - (m/1073741824%64)*1073741824,c)] (poleHead k p)
    else poleHead k p

theorem row_weights :
    weightOk 2 rawResidue0 = true ∧
    weightOk 2 rawResidue1 = true ∧
    weightOk 0 rawResidue2 = true ∧
    weightOk 2 rawResidue3 = true ∧
    weightOk 3 rawResidue4 = true ∧
    weightOk 2 rawResidue5 = true ∧
    weightOk 2 rawResidue6 = true ∧
    weightOk 4 rawResidue7 = true ∧
    weightOk 2 rawResidue8 = true ∧
    weightOk 3 rawResidue9 = true ∧
    weightOk 2 rawResidue10 = true := by decide +kernel

variable {E : Type*} [CommRing E]

structure PoleRows [Algebra ℚ E] (x : ℕ → E) : Prop where
  h0 : evalR 41 x (poleHead 2 rawResidue0) = 0
  h1 : evalR 41 x (poleHead 2 rawResidue1) = 0
  h2 : evalR 41 x (poleHead 0 rawResidue2) = 0
  h3 : evalR 41 x (poleHead 2 rawResidue3) = 0
  h4 : evalR 41 x (poleHead 3 rawResidue4) = 0
  h5 : evalR 41 x (poleHead 2 rawResidue5) = 0
  h6 : evalR 41 x (poleHead 2 rawResidue6) = 0
  h7 : evalR 41 x (poleHead 4 rawResidue7) = 0
  h8 : evalR 41 x (poleHead 2 rawResidue8) = 0
  h9 : evalR 41 x (poleHead 3 rawResidue9) = 0
  h10 : evalR 41 x (poleHead 2 rawResidue10) = 0

lemma monomial0 (x : ℕ → E) : evalMKey x 41 0 1 = x 0 := by
  have h : evalMKey x 41 0 1 = x 0 ^ 1 * (evalMKey x 40 1 0) := rfl
  rw [h, evalMKey_zero]
  ring

lemma monomial1 (x : ℕ → E) : evalMKey x 41 0 64 = x 1 := by
  have h : evalMKey x 41 0 64 = x 0 ^ 0 * (x 1 ^ 1 * (evalMKey x 39 2 0)) := rfl
  rw [h, evalMKey_zero]
  ring

lemma monomial2 (x : ℕ → E) : evalMKey x 41 0 4096 = x 2 := by
  have h : evalMKey x 41 0 4096 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 1 * (evalMKey x 38 3 0))) := rfl
  rw [h, evalMKey_zero]
  ring

lemma monomial3 (x : ℕ → E) : evalMKey x 41 0 262144 = x 3 := by
  have h : evalMKey x 41 0 262144 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 1 * (evalMKey x 37 4 0)))) := rfl
  rw [h, evalMKey_zero]
  ring

lemma monomial8 (x : ℕ → E) : evalMKey x 41 0 281474976710656 = x 8 := by
  have h : evalMKey x 41 0 281474976710656 = x 0 ^ 0 * (x 1 ^ 0 * (x 2 ^ 0 * (x 3 ^ 0 * (x 4 ^ 0 * (x 5 ^ 0 * (x 6 ^ 0 * (x 7 ^ 0 * (x 8 ^ 1 * (evalMKey x 32 9 0))))))))) := rfl
  rw [h, evalMKey_zero]
  ring

variable [Algebra ℚ E]

def pairAL := mergeRat (mulTermRat 281474976710656 1 (cr 4)) (mulTermRat 1 1 (cr 5))

theorem pairAL_eval (x : ℕ → E) :
    evalR 41 x pairAL = x 8 * cv x 4 + x 0 * cv x 5 := by
  rw [pairAL,evalR_merge,term4,term5]

theorem initial0 : poleHead 2 rawResidue0 = rawResidue0 := by decide +kernel

theorem initial6 : poleHead 2 rawResidue6 =
    mergeRat [(64,-3)] (negRat rawResidue0) := by decide +kernel

theorem initial8 : poleHead 2 rawResidue8 = [(0,-3),(4096,-1)] := by decide +kernel

theorem initial9 : poleHead 3 rawResidue9 =
    mergeRat [(0,8),(4096,16),(262144,-1)] (scaleRat 2 pairAL) := by decide +kernel

theorem initial10 : poleHead 2 rawResidue10 =
    mergeRat [(0,9),(4096,3)] pairAL := by decide +kernel

def part0 : RP := [(302231454903657293676544,24), (604462909811712633864192,-16), (604464063010294170910720,16/3), (19342813113834066795298816,1), (5070602400912917610384859332608,16), (5070602400914070808966396379136,-16/3), (20769187434139310514126383363391488,-1), (20769187434139311667324964900438016,1/3), (22300745198530623141535718272648361505980416,-120), (22300745198530623141837949727556416846168064,48), (22300745198530623141837950880754998383214592,-16), (22300745198530623160878531386486826347790336,2), (22300745198530623160878532539685407884836864,-2/3), (44601490397061246283071436545301121058471936,-120), (44601490397061246283071437698499702595518464,40)]
def part1 : RP := [(4398046511104,4)]
def part8 : RP := [(302232607825161900523520,-7), (604464062733217240711168,28), (604465215931798777757696,-28/3), (609185276294582279077888,-2/3), (609186429493163816124416,2/9), (19342814266755571402145792,3/8), (19645045721663626742333440,-4/3), (19645046874862208279379968,4/9), (1237940039285380274899124224,8), (1238242270740288330239311872,-32), (1238242271893486911776358400,32/3), (1257282852399218739740934144,2/3), (1257282853552417321277980672,-2/9), (79228162514264337593543950336,-1/2), (79228464745719245648884137984,1), (79228464746872444230421184512,-1/3), (5070602400914070531889466179584,-12), (5070602400915223730471003226112,4), (5070602405635284093254504546304,2/3), (5070602405636437291836041592832,-2/9), (324518553658426726787554067087360,16), (324518553658427879986135604133888,-16/3), (20769187434139311667047887970238464,5/8), (20769187434139312820246469507284992,-5/24), (22300745198530623141540440639131231151194112,1), (22300745198530623141837950880477921453015040,-14), (22300745198530623141837952033676502990061568,14/3), (22300745198530623160878532539408330954637312,3/4), (22300745198530623160878533692606912491683840,-1/4), (22300745198530624379475757558033034451615744,16), (22300745198530624379475758711231615988662272,-16/3), (22300745198530702369698232536990353096441856,-1), (22300745198530702369698233690188934633488384,1/3), (44601490397061246283076158911783990703685632,1), (44601490397061246283076160064982572240732160,-1/3), (27606985387162255149739023449108101809804435888681546220654494941708288,-1), (27606985387162255149739023449108101809804435888681547373853076478754816,1/3)]
theorem initial7 : poleHead 4 rawResidue7 =
    (mergeRat (mergeRat [(4096,8), (262144,-2)] (mulTermRat 1 1 part0)) (mergeRat (mulTermRat 64 1 part1) (mulTermRat 281474976710656 1 part8))) := by decide +kernel

theorem initial7_eval (x : ℕ → E) (ha : x 0 = 0) (hb : x 1 = 0) (hl : x 8 = 0) :
    evalR 41 x (poleHead 4 rawResidue7) = 8*x 2 - 2*x 3 := by
  rw [initial7,evalR_merge,evalR_merge,evalR_merge,
    evalR_mulTerm 41 x (d1:=1) (d2:=10) (by decide) (m:=1) (by decide +kernel) 1
      part0 (by decide +kernel),
    evalR_mulTerm 41 x (d1:=1) (d2:=10) (by decide) (m:=64) (by decide +kernel) 1
      part1 (by decide +kernel),
    evalR_mulTerm 41 x (d1:=1) (d2:=10) (by decide) (m:=281474976710656) (by decide +kernel) 1
      part8 (by decide +kernel),
    monomial0,monomial1,monomial8,ha,hb,hl,evalR,evalR,evalR,monomial2,monomial3]
  simp only [map_neg,map_ofNat]
  ring

#print axioms row_weights
#print axioms initial7_eval

end
end MultiplicationBudget.Ch3Shift
