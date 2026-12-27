import SixthBranchExpressions
import SixthBranchFreeSection

/-! Exact monic divisions in an algebra with square-zero first coordinate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.Lead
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
  [(524353,9/2), (528385,-12), (1074003969,1)],
  [(17039360,1)],
  [(16777281,-1/3), (16781313,1), (68719476737,-1/2)],
  [],
  [(262209,1), (266241,-2), (1073741825,1/3)],
  [(16777216,1/3)],
  [],
  [(262144,1)],
  [(4097,1)],
  [],
  [],
  [(0,1)]]

theorem topT : top T 12 := by decide +kernel

theorem okT : bounded T=true := by decide +kernel

def M : ArrayP := [
  [(1310720,-1), (34078720,-1/3)],
  [(1048641,-17/2), (1052673,23), (1074528257,-5/3), (1107296257,-1/9)],
  [(17563648,-5/3), (50331648,-1/27)],
  [(17301569,5), (17305601,-13), (1090781185,2/3), (68720001025,3/2)],
  [(1048576,1), (33816576,1/3)],
  [(786497,5), (790529,-14), (33554497,-1/9), (33558529,1/3), (1074266113,1), (68736253953,-1/3)],
  [(17301504,1)],
  [(17039425,-1/3), (17043457,2/3), (1090519041,2/9), (68719738881,-1)],
  [(786432,-1), (33554432,1/9)],
  [(524353,-3/2), (528385,5), (1074003969,-1/3)],
  [(17039360,-1/3)],
  [(16781313,-1/3), (68719476737,1/2)],
  [(524288,1)],
  [(262209,-2), (266241,4), (1073741825,-1/3)],
  [(16777216,-1/3)],
  [],
  [(262144,-1)],
  [(65,1), (4097,-1)],
  [],
  [],
  [(0,1)]]

theorem okM : bounded M=true := by decide +kernel

def V : ArrayP := [
  [(524288,3)],
  [(262209,-4), (266241,10), (1073741825,-2/3)],
  [(16777216,-2/3)],
  [],
  [(262144,-2)],
  [(65,1), (4097,-2)],
  [],
  [],
  [(0,1)]]

theorem topV : top V 8 := by decide +kernel

theorem okV : bounded V=true := by decide +kernel

def W : ArrayP := [
  [(262144,3)],
  [(65,-1), (4097,3)],
  [],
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
end MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.Lead
