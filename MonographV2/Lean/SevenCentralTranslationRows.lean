import SevenTaylorUndoRetained
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- The actual even block of F_r. The correction +462 r rho in row40
is propagated with exactly the original -462 choose(20,i) r^(21-i)
rho coefficient, hence is undone by the original matrix. -/
theorem sevenCentralEvenInverseRow (f:Polynomial ℝ) (r rho:ℝ) (i:ℕ)
    (hdeg:f.natDegree ≤ 20) (hlo:3 ≤ i) (hhi:i ≤ 20):
    -462*(Nat.choose 20 i:ℝ)*r^(21-i)*rho+
      (∑ j∈Finset.Icc 3 20,((taylor (-r) f).coeff j+
        (if j=20 then 462*r*rho else 0))*(Nat.choose j i:ℝ)*r^(j-i))=
      f.coeff i:=by
  have hs:(∑ j∈Finset.Icc 3 20,((taylor (-r) f).coeff j+
      (if j=20 then 462*r*rho else 0))*(Nat.choose j i:ℝ)*r^(j-i))=
      (∑ j∈Finset.Icc 3 20,(taylor (-r) f).coeff j*(Nat.choose j i:ℝ)*r^(j-i))+
        (462*r*rho)*(Nat.choose 20 i:ℝ)*r^(20-i):=by
    simp only [add_mul,Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single 20]
    · simp
    · intro j _ hj
      simp [hj]
    · intro h
      exact (h (by decide)).elim
  rw [hs,sevenTaylorUndoRetained f r 20 3 i hdeg hlo]
  have hp:21-i=20-i+1:=by omega
  rw [hp,pow_succ]
  ring

/-- The degree19 odd coefficient xi is retained separately as the
second external coordinate, and is invariant under translation. -/
theorem sevenCentralOddTopTranslated (f:Polynomial ℝ) (r:ℝ)
    (hd:f.natDegree ≤ 19):
    (taylor (-r) f).coeff 19=f.coeff 19:=by
  rw [sevenTaylorCoeffRange f (-r) 19 19 hd]
  rw [Finset.sum_eq_single 19]
  · simp
  · intro j hj hne
    have h:j<19:=by
      have hh:=Finset.mem_range.mp hj
      omega
    simp [Nat.choose_eq_zero_of_lt h]
  · intro h
    exact (h (by decide)).elim

/-- The actual odd block of F_r. Degree19 is the original xi column;
only lower rows1,...,18 are summed, not arbitrary omitted coefficients. -/
theorem sevenCentralOddInverseRow (f:Polynomial ℝ) (r xi:ℝ) (i:ℕ)
    (hdeg:f.natDegree ≤ 19) (hlo:1 ≤ i) (hxi:f.coeff 19=xi):
    (Nat.choose 19 i:ℝ)*r^(19-i)*xi+
      ∑ j∈Finset.Icc 1 18,(taylor (-r) f).coeff j*(Nat.choose j i:ℝ)*r^(j-i)=
      f.coeff i:=by
  have h:=sevenTaylorUndoRetained f r 19 1 i hdeg hlo
  have hset:Finset.Icc (1:ℕ) 19=insert 19 (Finset.Icc 1 18):=by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_insert]
    omega
  rw [hset,Finset.sum_insert] at h
  · rw [sevenCentralOddTopTranslated f r hdeg,hxi] at h
    calc
      _=xi*(Nat.choose 19 i:ℝ)*r^(19-i)+
          ∑ j∈Finset.Icc 1 18,(taylor (-r) f).coeff j*(Nat.choose j i:ℝ)*r^(j-i):=by ring
      _=f.coeff i:=h
  · decide

#print axioms sevenCentralEvenInverseRow
#print axioms sevenCentralOddInverseRow
end
end ChapterSixVolume
