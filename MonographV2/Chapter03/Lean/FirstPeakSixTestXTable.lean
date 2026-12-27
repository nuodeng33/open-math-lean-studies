import SixthBranchExpressions
import SixthBranchFreeSection

/-! Exact reversed quotient checks on the regular first direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.TestX
open MF25.ReflectionSixthPacket Source.Calc RatJet
set_option maxHeartbeats 3800000
set_option maxRecDepth 43000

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
  [],
  [],
  [(4161,1/15)],
  [],
  [],
  [(4096,1/3)],
  [],
  [],
  [(65,2/5)],
  [],
  [],
  [(0,1)]]

theorem topT : top T 12 := by decide +kernel

theorem okT : bounded T=true := by decide +kernel

def M : ArrayP := [
  [],
  [],
  [(12288,-1/27)],
  [],
  [],
  [(8257,1/45)],
  [],
  [],
  [(8192,1/9)],
  [],
  [],
  [(4161,-2/15)],
  [],
  [],
  [(4096,-1/3)],
  [],
  [],
  [(65,3/5)],
  [],
  [],
  [(0,1)]]

theorem okM : bounded M=true := by decide +kernel

def V : ArrayP := [
  [],
  [],
  [(4096,-2/3)],
  [],
  [],
  [(65,1/5)],
  [],
  [],
  [(0,1)]]

theorem topV : top V 8 := by decide +kernel

theorem okV : bounded V=true := by decide +kernel

def W : ArrayP := [
  [],
  [(65,1/5)],
  [],
  [],
  [(0,1)]]

theorem okW : bounded W=true := by decide +kernel

def D : ArrayP := [
  [(262144,1)],
  [],
  [],
  [(4161,1/15)],
  [],
  [],
  [(4096,1/3)],
  [],
  [],
  [(65,2/5)],
  [],
  [],
  [(0,1)]]

theorem topD : top D 12 := by decide +kernel

theorem okD : bounded D=true := by decide +kernel

def Q : ArrayP := [
  [],
  [],
  [(12288,-1/27), (266240,2/3)],
  [],
  [],
  [(8257,1/45), (262209,-1/5)],
  [],
  [],
  [(8192,1/9), (262144,-1)],
  [],
  [],
  [(4161,-2/15)],
  [],
  [],
  [(4096,-1/3)],
  [],
  [],
  [(65,3/5)],
  [],
  [],
  [(0,1)]]

theorem okQ : bounded Q=true := by decide +kernel

def U : ArrayP := [
  [],
  [],
  [],
  [],
  [(0,1)]]

theorem topU : top U 4 := by decide +kernel

theorem okU : bounded U=true := by decide +kernel

def H0 : ArrayP := [
  [(8192,1/3), (262144,-1)],
  [],
  [],
  [(4161,1/15)],
  [],
  [],
  [(4096,1/3)],
  [],
  [],
  [(65,2/5)],
  [],
  [],
  [(0,1)]]

theorem okH0 : bounded H0=true := by decide +kernel

def Y1 : ArrayP := [
  [],
  [],
  [],
  [],
  [(8192,1/3), (262144,-1)],
  [],
  [],
  [(4161,1/15)],
  [],
  [],
  [(4096,1/3)],
  [],
  [],
  [(65,2/5)],
  [],
  [],
  [(0,1)],
  []]

def H1 : ArrayP := [
  [],
  [],
  [(4096,1)],
  [],
  [],
  [(65,1/5)],
  [],
  [],
  [(0,1)]]

theorem okH1 : bounded H1=true := by decide +kernel

def Y2 : ArrayP := [
  [],
  [],
  [],
  [],
  [],
  [],
  [(4096,1)],
  [],
  [],
  [(65,1/5)],
  [],
  [],
  [(0,1)],
  []]

def H2 : ArrayP := [
  [],
  [],
  [],
  [],
  [(0,1)]]

theorem okH2 : bounded H2=true := by decide +kernel

def Y3 : ArrayP := [
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [],
  [(0,1)],
  []]

def H3 : ArrayP := [
  [(0,1)]]

theorem okH3 : bounded H3=true := by decide +kernel

theorem div0 : check 1 12 Y T M=true := by decide +kernel

theorem div1 : check 1 12 M T V=true := by decide +kernel

theorem div2 : check 1 8 T V W=true := by decide +kernel

theorem div3 : check 1 12 Y D Q=true := by decide +kernel

theorem div4 : check 1 8 Q V H0=true := by decide +kernel

theorem div5 : check 1 8 Y1 V H1=true := by decide +kernel

theorem div6 : check 1 8 Y2 V H2=true := by decide +kernel

theorem div7 : check 1 8 Y3 V H3=true := by decide +kernel

theorem mul1 : Y1=product 1 U H0 := by decide +kernel

theorem mul2 : Y2=product 1 U H1 := by decide +kernel

theorem mul3 : Y3=product 1 U H2 := by decide +kernel

#print axioms topY
#print axioms topT
#print axioms okT
#print axioms okM
#print axioms topV
#print axioms okV
#print axioms okW
#print axioms topD
#print axioms okD
#print axioms okQ
#print axioms topU
#print axioms okU
#print axioms okH0
#print axioms okH1
#print axioms okH2
#print axioms okH3
#print axioms div0
#print axioms div1
#print axioms div2
#print axioms div3
#print axioms div4
#print axioms div5
#print axioms div6
#print axioms div7
#print axioms mul1
#print axioms mul2
#print axioms mul3
end MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.TestX
