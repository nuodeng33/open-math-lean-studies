import PFSurface
import PFPrecision

namespace PFInt

theorem solveCongruence (m N a : ℤ) :
    (∃ k t : ℤ, a = m*k + N*t) ↔ (Int.gcd m N : ℤ) ∣ a := by
  constructor
  · rintro ⟨k,t,rfl⟩
    obtain ⟨u,hu⟩ := Int.gcd_dvd_left m N
    obtain ⟨v,hv⟩ := Int.gcd_dvd_right m N
    refine ⟨u*k+v*t,?_⟩
    calc
      _ = (↑(Int.gcd m N)*u)*k + (↑(Int.gcd m N)*v)*t := by rw [← hu,← hv]
      _ = _ := by ring
  · rintro ⟨k,h⟩
    refine ⟨Int.gcdA m N * k,Int.gcdB m N * k,?_⟩
    rw [h, Int.gcd_eq_gcd_ab]
    ring

def realizes (q a N : ℤ) : Prop :=
  ∃ (x : Rad) (y : Cross),
    let t := byTwo ⟨1,1,q,q⟩ x
    let b := residualInts q
    a*b.ab = t.ab + N*y.ab ∧ a*b.ac = t.ac + N*y.ac ∧ a*b.aw = t.aw + N*y.aw ∧
    a*b.bc = t.bc + N*y.bc ∧ a*b.bw = t.bw + N*y.bw ∧ a*b.cw = t.cw + N*y.cw

theorem read_relation (q a N : ℤ) (x : Rad) (y : Cross)
    (ab : a*(residualInts q).ab = (byTwo ⟨1,1,q,q⟩ x).ab + N*y.ab)
    (ac : a*(residualInts q).ac = (byTwo ⟨1,1,q,q⟩ x).ac + N*y.ac)
    (bc : a*(residualInts q).bc = (byTwo ⟨1,1,q,q⟩ x).bc + N*y.bc) :
    a = 2*q*(-x.b) + N * read q y := by
  calc
    _ = a * read q (residualInts q) := by rw [targetUnit,mul_one]
    _ = a*(residualInts q).ac - a*(residualInts q).bc -
          q*(a*(residualInts q).ab) := by unfold read;ring
    _ = read q (byTwo ⟨1,1,q,q⟩ x) + N * read q y := by
      rw [ab, ac, bc]
      unfold read
      ring
    _ = _ := by rw [fourColumns];ring

theorem real_exact (q a N : ℤ) :
    realizes q a N ↔ (Int.gcd (2*q) N : ℤ) ∣ a := by
  rw [← solveCongruence]
  constructor
  · rintro ⟨x,y,ab,ac,_,bc,_⟩
    exact ⟨-x.b,read q y,read_relation q a N x y ab ac bc⟩
  · rintro ⟨k,t,rfl⟩
    refine ⟨⟨k,-k,q*k,q*k⟩,⟨0,t,t,0,0,q*t⟩,?_⟩
    simp only [byTwo,residualInts]
    repeat' constructor
    all_goals ring

def pairRealizes (g a N : ℤ) : Prop :=
  ∃ (u v w t : ℤ) (y : Pair),
    let s := columnK3 g u v w t
    0 = s.p₁ + N*y.p₁ ∧ 0 = s.p₂ + N*y.p₂ ∧ 0 = s.hh + N*y.hh ∧
    -a = s.hf + N*y.hf ∧ a = s.fh + N*y.fh ∧ 0 = s.ff + N*y.ff

theorem pair_exact (g a N : ℤ) :
    pairRealizes g a N ↔ (Int.gcd g N : ℤ) ∣ a := by
  rw [← solveCongruence]
  constructor
  · rintro ⟨u,v,w,t,y,h₁,_,_,_,h₂,_⟩
    refine ⟨-u,readK3 y,?_⟩
    calc
      _ = a - 0 := by ring
      _ = readK3 (columnK3 g u v w t)+N*readK3 y := by rw [h₁,h₂];unfold readK3;ring
      _ = _ := by rw [probeK3];ring
  · rintro ⟨k,z,rfl⟩
    refine ⟨-k,g*k,k,-g*k,⟨0,0,0,-z,z,0⟩,?_⟩
    simp only [columnK3]
    repeat' constructor
    all_goals ring

end PFInt
