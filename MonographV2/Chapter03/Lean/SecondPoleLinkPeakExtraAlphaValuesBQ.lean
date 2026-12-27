import SecondPoleLinkPeakExtraAlphaCore
import SecondPoleLinkPeakExtraAlphaRows

namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
noncomputable section
set_option maxHeartbeats 28000000
set_option maxRecDepth 60000
namespace ChartBQ

def z0 : Table := [
    (1,7),
    (33,-6),
    (65,-3),
    (32769,12),
    (33793,6)]

def z1 : Table := [
    (33554432,7),
    (33554464,-6),
    (33554496,-3),
    (33587200,12),
    (33588224,6)]

def z2 : Table := [
    (1048576,7),
    (1048608,-6),
    (1048640,-3),
    (1081344,12),
    (1082368,6)]

def z3 : Table := [
    (1,-2),
    (33,-8),
    (65,-18),
    (1025,-6),
    (1057,-6),
    (32769,-3),
    (32801,-18),
    (32833,-9),
    (33793,-12)]

def z4 : Table := [
    (33554432,-2),
    (33554464,-8),
    (33554496,-18),
    (33555456,-6),
    (33555488,-6),
    (33587200,-3),
    (33587232,-18),
    (33587264,-9),
    (33588224,-12)]

def z5 : Table := [
    (1048576,-2),
    (1048608,-8),
    (1048640,-18),
    (1049600,-6),
    (1049632,-6),
    (1081344,-3),
    (1081376,-18),
    (1081408,-9),
    (1082368,-12)]

def z6 : Table := [
    (1,-2),
    (33,-2),
    (1048576,1),
    (33587200,6)]

def z7 : Table := [
    (1,7),
    (33,-6),
    (65,-3),
    (1048576,-2),
    (1048608,3),
    (33554432,12),
    (33555456,6)]

def z8 : Table := [
    (1,-8),
    (33,-36),
    (1025,-6),
    (32769,-18),
    (32801,-18),
    (1048576,4),
    (1048608,6),
    (1081344,9),
    (33554432,-18),
    (33554464,-18),
    (33587200,-36)]

def z9 : Table := [
    (1,-2),
    (33,-8),
    (65,-18),
    (1025,-6),
    (1057,-6),
    (1048576,1),
    (1048608,4),
    (1048640,3),
    (1049600,3),
    (33554432,-3),
    (33554464,-18),
    (33554496,-9),
    (33555456,-12)]

def z10 : Table := [
    (1,10),
    (33,-18),
    (1025,-6),
    (32769,14),
    (32801,-18),
    (33793,-4),
    (1048576,-1),
    (1048608,6),
    (1049600,2),
    (1081344,-1),
    (1081376,6),
    (1082368,2),
    (33554432,14),
    (33554464,-18),
    (33555456,-4),
    (33587200,18),
    (33587232,-12)]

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
  e9 : value z z9=0
  e10 : value z z10=0

theorem reduction [CharZero K] (f s t r c e : K)
    (h : Low 0 0 f 1 s r t c 0 e) :
    Data ⟨f,t,c,r,e,s⟩ := by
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
    linear_combination (3)*(f*h6)
  · norm_num [value,word,z1]
    linear_combination (3)*(s*h6)
  · norm_num [value,word,z2]
    linear_combination (3)*(e*h6)
  · norm_num [value,word,z3]
    linear_combination (3)*(f*h9)
  · norm_num [value,word,z4]
    linear_combination (3)*(s*h9)
  · norm_num [value,word,z5]
    linear_combination (3)*(e*h9)
  · norm_num [value,word,z6]
    linear_combination (3)*(h4)
  · norm_num [value,word,z7]
    linear_combination (3)*(h5)
  · norm_num [value,word,z8]
    linear_combination (9)*(h7)
  · norm_num [value,word,z9]
    linear_combination (3)*(h8)
  · norm_num [value,word,z10]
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
#print axioms z9
#print axioms z10
#print axioms Data
#print axioms reduction

end ChartBQ
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Alpha
