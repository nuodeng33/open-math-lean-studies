import SecondPoleLinkPeakExtraAlphaCore
import SecondPoleLinkPeakExtraAlphaRows

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 60000
namespace ChartP

def z0 : Table := [
    (0,7),
    (1,-96),
    (32,-6),
    (33,120),
    (64,-3),
    (32768,12),
    (33792,6)]

def z1 : Table := [
    (1048576,7),
    (1048577,-96),
    (1048608,-6),
    (1048609,120),
    (1048640,-3),
    (1081344,12),
    (1082368,6)]

def z2 : Table := [
    (0,-2),
    (1,36),
    (32,-8),
    (33,168),
    (64,-18),
    (65,108),
    (97,-24),
    (1024,-6),
    (1025,120),
    (1056,-6),
    (32768,-3),
    (32800,-18),
    (32832,-9),
    (33792,-12)]

def z3 : Table := [
    (1048576,-2),
    (1048577,36),
    (1048608,-8),
    (1048609,168),
    (1048640,-18),
    (1048641,108),
    (1048673,-24),
    (1049600,-6),
    (1049601,120),
    (1049632,-6),
    (1081344,-3),
    (1081376,-18),
    (1081408,-9),
    (1082368,-12)]

def z4 : Table := [
    (0,-1),
    (2,585),
    (3,-5040),
    (4,10800),
    (34,45),
    (35,1080),
    (1027,1080),
    (65538,-135),
    (1081344,54)]

def z5 : Table := [
    (0,-1),
    (1,40),
    (2,-360),
    (32,-1),
    (34,180),
    (65536,3),
    (1048576,12),
    (1049600,6)]

def z6 : Table := [
    (0,-2),
    (1,42),
    (2,20),
    (3,-3510),
    (4,5760),
    (33,-18),
    (34,450),
    (35,-3060),
    (36,3600),
    (67,-90),
    (1026,15),
    (1027,-360),
    (32768,-3),
    (32770,630),
    (32771,-1440),
    (32802,90),
    (33795,180),
    (65537,-18),
    (65538,90),
    (1048576,-18),
    (1048577,288),
    (1048608,-18),
    (1049601,-36),
    (1081344,-36)]

def z7 : Table := [
    (0,-4),
    (1,126),
    (2,-972),
    (32,-18),
    (33,252),
    (65,-54),
    (66,540),
    (1024,-3),
    (1026,540),
    (32768,-18),
    (32769,288),
    (32800,-18),
    (33793,-36),
    (65536,-18),
    (1048576,-9),
    (1048608,-54),
    (1048640,-27),
    (1049600,-36)]

def z8 : Table := [
    (0,-1),
    (1,56),
    (2,-982),
    (3,5850),
    (4,-4140),
    (33,-18),
    (34,711),
    (35,-6720),
    (36,11880),
    (66,-27),
    (67,450),
    (68,-1620),
    (100,360),
    (1025,-3),
    (1026,135),
    (1027,-1290),
    (1028,3000),
    (1059,-30),
    (32768,-3),
    (32769,102),
    (32770,-910),
    (32771,885),
    (32801,-18),
    (32802,450),
    (32803,-1530),
    (32835,135),
    (33794,50),
    (33795,-300),
    (65536,-2),
    (65537,30),
    (65538,-45),
    (65570,30),
    (1048576,14),
    (1048577,-177),
    (1048608,-18),
    (1048609,306),
    (1048641,-27),
    (1049600,-4),
    (1049601,60),
    (1081344,18),
    (1081376,-12)]

variable {K : Type} [Field K]

structure Data (z : Point K) : Prop where
  e0 : value z z0=0
  e1 : value z z1=0
  e2 : value z z2=0
  e3 : value z z3=0
  e4 : value z z4=0
  e5 : value z z5=0
  e6 : value z z6=0
  e7 : value z z7=0
  e8 : value z z8=0

theorem reduction [CharZero K] (b t r c e : K)
    (h : Low (b*(-5*b^2/2)) b (-5*b^2/2) 1 (r*(-5*b^2/2)+e) r t c 1 0) :
    Data ⟨b,t,c,r,e,0⟩ := by
  obtain ⟨h4,h5,h6,h7,h8,h9,h10⟩ := h
  unfold Rows.d4 at h4
  unfold Rows.d5 at h5
  unfold Rows.d6 at h6
  unfold Rows.d7 at h7
  unfold Rows.d8 at h8
  unfold Rows.d9 at h9
  unfold Rows.d10 at h10
  constructor
  · norm_num [value,word,z0]
    linear_combination (3)*(h6)
  · norm_num [value,word,z1]
    linear_combination (3)*(e*h6)
  · norm_num [value,word,z2]
    linear_combination (3)*(h9)
  · norm_num [value,word,z3]
    linear_combination (3)*(e*h9)
  · norm_num [value,word,z4]
    linear_combination (27)*(h4)
  · norm_num [value,word,z5]
    linear_combination (3)*((h5-(-5*b^2/2)*h6))
  · norm_num [value,word,z6]
    linear_combination (9)*(h7)
  · norm_num [value,word,z7]
    linear_combination (9)*((h8-(-5*b^2/2)*h9))
  · norm_num [value,word,z8]
    linear_combination (3)*(h10)

#print axioms z0
#print axioms z1
#print axioms z2
#print axioms z3
#print axioms z4
#print axioms z5
#print axioms z6
#print axioms z7
#print axioms z8
#print axioms Data
#print axioms reduction

end ChartP
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
