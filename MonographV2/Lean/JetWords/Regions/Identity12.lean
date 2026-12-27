import SevenNormThenRingPilot
import JetWords.Regions.Identity09
import JetWords.Regions.Identity10
import JetWords.Regions.Identity01
import JetWords.Regions.Identity02
import JetWords.Regions.Identity03
import JetWords.Regions.Identity11
import JetWords.Regions.Identity04
import JetWords.Regions.Identity06
import SevenDirectGuard
import SevenNormModes
import JetWords.Regions.Identity07
import JetWords.Regions.Identity08

-- SevenDirectCubeFGVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeFGRow34 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[34]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (34:ℕ) := by
  change v 2042 = _
  have h2042 := hg 2042 (.add 978 2019) (by decide +kernel)
  have h2019 := hg 2019 (.add 1985 2018) (by decide +kernel)
  have h2018 := hg 2018 (.mul 305 979) (by decide +kernel)
  have h1985 := hg 1985 (.add 1977 1984) (by decide +kernel)
  have h1984 := hg 1984 (.mul 37 1982) (by decide +kernel)
  have h1982 := hg 1982 (.mul 304 762) (by decide +kernel)
  have h1977 := hg 1977 (.add 1929 1976) (by decide +kernel)
  have h1976 := hg 1976 (.mul 304 892) (by decide +kernel)
  have h1929 := hg 1929 (.add 1897 1928) (by decide +kernel)
  have h1928 := hg 1928 (.mul 894 945) (by decide +kernel)
  have h1897 := hg 1897 (.add 1889 1896) (by decide +kernel)
  have h1896 := hg 1896 (.mul 37 1894) (by decide +kernel)
  have h1894 := hg 1894 (.mul 302 764) (by decide +kernel)
  have h1889 := hg 1889 (.add 1839 1888) (by decide +kernel)
  have h1888 := hg 1888 (.mul 302 762) (by decide +kernel)
  have h1839 := hg 1839 (.add 1801 1838) (by decide +kernel)
  have h1838 := hg 1838 (.mul 896 944) (by decide +kernel)
  have h1801 := hg 1801 (.add 1749 1800) (by decide +kernel)
  have h1800 := hg 1800 (.mul 764 942) (by decide +kernel)
  have h1749 := hg 1749 (.add 936 1748) (by decide +kernel)
  have h1748 := hg 1748 (.mul 765 940) (by decide +kernel)
  simp only [graphOpReal] at h2042 h2019 h2018 h1985 h1984 h1982 h1977 h1976 h1929 h1928 h1897 h1896 h1894 h1889 h1888 h1839 h1838 h1801 h1800 h1749 h1748
  simp only [h2042,h2019,h2018,h1985,h1984,h1982,h1977,h1976,h1929,h1928,h1897,h1896,h1894,h1889,h1888,h1839,h1838,h1801,h1800,h1749,h1748]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow35 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[35]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (35:ℕ) := by
  change v 2043 = _
  have h2043 := hg 2043 (.add 888 2021) (by decide +kernel)
  have h2021 := hg 2021 (.add 1981 2020) (by decide +kernel)
  have h2020 := hg 2020 (.mul 305 892) (by decide +kernel)
  have h1981 := hg 1981 (.add 1931 1980) (by decide +kernel)
  have h1980 := hg 1980 (.mul 304 894) (by decide +kernel)
  have h1931 := hg 1931 (.add 1893 1930) (by decide +kernel)
  have h1930 := hg 1930 (.mul 762 945) (by decide +kernel)
  have h1893 := hg 1893 (.add 1841 1892) (by decide +kernel)
  have h1892 := hg 1892 (.mul 302 896) (by decide +kernel)
  have h1841 := hg 1841 (.add 1805 1840) (by decide +kernel)
  have h1840 := hg 1840 (.mul 764 944) (by decide +kernel)
  have h1805 := hg 1805 (.add 938 1804) (by decide +kernel)
  have h1804 := hg 1804 (.mul 765 942) (by decide +kernel)
  simp only [graphOpReal] at h2043 h2021 h2020 h1981 h1980 h1931 h1930 h1893 h1892 h1841 h1840 h1805 h1804
  simp only [h2043,h2021,h2020,h1981,h1980,h1931,h1930,h1893,h1892,h1841,h1840,h1805,h1804]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow36 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[36]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (36:ℕ) := by
  change v 2044 = _
  have h2044 := hg 2044 (.add 979 2023) (by decide +kernel)
  have h2023 := hg 2023 (.add 1991 2022) (by decide +kernel)
  have h2022 := hg 2022 (.mul 305 894) (by decide +kernel)
  have h1991 := hg 1991 (.add 1983 1990) (by decide +kernel)
  have h1990 := hg 1990 (.mul 37 1988) (by decide +kernel)
  have h1988 := hg 1988 (.mul 304 764) (by decide +kernel)
  have h1983 := hg 1983 (.add 1933 1982) (by decide +kernel)
  have h1982 := hg 1982 (.mul 304 762) (by decide +kernel)
  have h1933 := hg 1933 (.add 1895 1932) (by decide +kernel)
  have h1932 := hg 1932 (.mul 896 945) (by decide +kernel)
  have h1895 := hg 1895 (.add 1843 1894) (by decide +kernel)
  have h1894 := hg 1894 (.mul 302 764) (by decide +kernel)
  have h1843 := hg 1843 (.add 940 1842) (by decide +kernel)
  have h1842 := hg 1842 (.mul 765 944) (by decide +kernel)
  simp only [graphOpReal] at h2044 h2023 h2022 h1991 h1990 h1988 h1983 h1982 h1933 h1932 h1895 h1894 h1843 h1842
  simp only [h2044,h2023,h2022,h1991,h1990,h1988,h1983,h1982,h1933,h1932,h1895,h1894,h1843,h1842]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow37 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[37]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (37:ℕ) := by
  change v 2045 = _
  have h2045 := hg 2045 (.add 892 2025) (by decide +kernel)
  have h2025 := hg 2025 (.add 1987 2024) (by decide +kernel)
  have h2024 := hg 2024 (.mul 305 762) (by decide +kernel)
  have h1987 := hg 1987 (.add 1935 1986) (by decide +kernel)
  have h1986 := hg 1986 (.mul 304 896) (by decide +kernel)
  have h1935 := hg 1935 (.add 1899 1934) (by decide +kernel)
  have h1934 := hg 1934 (.mul 764 945) (by decide +kernel)
  have h1899 := hg 1899 (.add 942 1898) (by decide +kernel)
  have h1898 := hg 1898 (.mul 302 765) (by decide +kernel)
  simp only [graphOpReal] at h2045 h2025 h2024 h1987 h1986 h1935 h1934 h1899 h1898
  simp only [h2045,h2025,h2024,h1987,h1986,h1935,h1934,h1899,h1898]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow38 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[38]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (38:ℕ) := by
  change v 2046 = _
  have h2046 := hg 2046 (.add 894 2027) (by decide +kernel)
  have h2027 := hg 2027 (.add 1989 2026) (by decide +kernel)
  have h2026 := hg 2026 (.mul 305 896) (by decide +kernel)
  have h1989 := hg 1989 (.add 1937 1988) (by decide +kernel)
  have h1988 := hg 1988 (.mul 304 764) (by decide +kernel)
  have h1937 := hg 1937 (.add 944 1936) (by decide +kernel)
  have h1936 := hg 1936 (.mul 765 945) (by decide +kernel)
  simp only [graphOpReal] at h2046 h2027 h2026 h1989 h1988 h1937 h1936
  simp only [h2046,h2027,h2026,h1989,h1988,h1937,h1936]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow39 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[39]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (39:ℕ) := by
  change v 2047 = _
  have h2047 := hg 2047 (.add 762 2029) (by decide +kernel)
  have h2029 := hg 2029 (.add 1993 2028) (by decide +kernel)
  have h2028 := hg 2028 (.mul 305 764) (by decide +kernel)
  have h1993 := hg 1993 (.add 302 1992) (by decide +kernel)
  have h1992 := hg 1992 (.mul 304 765) (by decide +kernel)
  simp only [graphOpReal] at h2047 h2029 h2028 h1993 h1992
  simp only [h2047,h2029,h2028,h1993,h1992]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow40 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[40]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (40:ℕ) := by
  change v 2048 = _
  have h2048 := hg 2048 (.add 896 2031) (by decide +kernel)
  have h2031 := hg 2031 (.add 945 2030) (by decide +kernel)
  have h2030 := hg 2030 (.mul 305 765) (by decide +kernel)
  simp only [graphOpReal] at h2048 h2031 h2030
  simp only [h2048,h2031,h2030]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow41 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[41]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (41:ℕ) := by
  change v 2049 = _
  have h2049 := hg 2049 (.add 304 764) (by decide +kernel)
  simp only [graphOpReal] at h2049
  simp only [h2049]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow42 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[42]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (42:ℕ) := by
  change v 2050 = _
  have h2050 := hg 2050 (.add 305 765) (by decide +kernel)
  simp only [graphOpReal] at h2050
  simp only [h2050]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow43 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[43]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (43:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitFG,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeFGRow44 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[44]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (44:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ,sevenCubeLitFG,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeFGActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=45) sevenCubeLitFG v =
      (fun i : Fin 45 => convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) i.val) := by
  funext i
  fin_cases i
  · exact sevenCubeFGRow00 x v hg
  · exact sevenCubeFGRow01 x v hg
  · exact sevenCubeFGRow02 x v hg
  · exact sevenCubeFGRow03 x v hg
  · exact sevenCubeFGRow04 x v hg
  · exact sevenCubeFGRow05 x v hg
  · exact sevenCubeFGRow06 x v hg
  · exact sevenCubeFGRow07 x v hg
  · exact sevenCubeFGRow08 x v hg
  · exact sevenCubeFGRow09 x v hg
  · exact sevenCubeFGRow10 x v hg
  · exact sevenCubeFGRow11 x v hg
  · exact sevenCubeFGRow12 x v hg
  · exact sevenCubeFGRow13 x v hg
  · exact sevenCubeFGRow14 x v hg
  · exact sevenCubeFGRow15 x v hg
  · exact sevenCubeFGRow16 x v hg
  · exact sevenCubeFGRow17 x v hg
  · exact sevenCubeFGRow18 x v hg
  · exact sevenCubeFGRow19 x v hg
  · exact sevenCubeFGRow20 x v hg
  · exact sevenCubeFGRow21 x v hg
  · exact sevenCubeFGRow22 x v hg
  · exact sevenCubeFGRow23 x v hg
  · exact sevenCubeFGRow24 x v hg
  · exact sevenCubeFGRow25 x v hg
  · exact sevenCubeFGRow26 x v hg
  · exact sevenCubeFGRow27 x v hg
  · exact sevenCubeFGRow28 x v hg
  · exact sevenCubeFGRow29 x v hg
  · exact sevenCubeFGRow30 x v hg
  · exact sevenCubeFGRow31 x v hg
  · exact sevenCubeFGRow32 x v hg
  · exact sevenCubeFGRow33 x v hg
  · exact sevenCubeFGRow34 x v hg
  · exact sevenCubeFGRow35 x v hg
  · exact sevenCubeFGRow36 x v hg
  · exact sevenCubeFGRow37 x v hg
  · exact sevenCubeFGRow38 x v hg
  · exact sevenCubeFGRow39 x v hg
  · exact sevenCubeFGRow40 x v hg
  · exact sevenCubeFGRow41 x v hg
  · exact sevenCubeFGRow42 x v hg
  · exact sevenCubeFGRow43 x v hg
  · exact sevenCubeFGRow44 x v hg

#print axioms sevenCubeFGActualVec
end
end ChapterSixVolume
end

-- SevenDirectConeAssembly.lean
section
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- Beyond the actual product slots all original convolution terms vanish.
This permits replacing shorter literal products by the same untruncated
coefficient formula, without a new target/circuit. -/
theorem sevenConv_above {n m : ℕ} (tau rho : ℝ) (A : Fin n → ℝ) (B : Fin m → ℝ)
    (k : ℕ) (hk : n+m-1≤k) : convCoeff tau rho A B k=0 := by
  unfold convCoeff
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  have hij : i.val+j.val<n+m-1 := by omega
  have hn : k≠i.val+j.val := by omega
  have hn' : k+2≠i.val+j.val := by omega
  simp [slotPairCoeff,hn,hn']

theorem sevenPadConv {n m : ℕ} (tau rho : ℝ) (A : Fin n → ℝ) (B : Fin m → ℝ)
    (k : ℕ) :
    zeroPad (fun i : Fin (n+m-1) => convCoeff tau rho A B i.val) k
      = convCoeff tau rho A B k := by
  by_cases h : k<n+m-1
  · simp [zeroPad,h]
  · simp [zeroPad,h,sevenConv_above tau rho A B k (le_of_not_gt h)]

/-- Exact fixed square-product dimensions of the original F rows. -/
theorem sevenPadConv13 (tau rho : ℝ) (A : Fin 13 → ℝ) (k : ℕ) :
    zeroPad (fun i : Fin 25 => convCoeff tau rho A A i.val) k
      = convCoeff tau rho A A k := by
  exact sevenPadConv tau rho A A k

theorem sevenPadConv9 (tau rho : ℝ) (A : Fin 9 → ℝ) (k : ℕ) :
    zeroPad (fun i : Fin 17 => convCoeff tau rho A A i.val) k
      = convCoeff tau rho A A k := by
  exact sevenPadConv tau rho A A k

theorem sevenPadCross (tau rho : ℝ) (M : Fin 13 → ℝ) (R N K : Fin 9 → ℝ)
    (k : ℕ) :
    zeroPad (fun i : Fin 21 => convCoeff tau rho M R i.val - convCoeff tau rho N K i.val) k
      = convCoeff tau rho M R k - convCoeff tau rho N K k := by
  by_cases h : k<21
  · simp [zeroPad,h]
  · have h1 : 13+9-1≤k := by omega
    have h2 : 9+9-1≤k := by omega
    simp [zeroPad,h,sevenConv_above tau rho M R k h1,sevenConv_above tau rho N K k h2]

theorem sevenGraphActiveIndex_lt (i : Fin 36) : sevenGraphActiveIndex i<45 := by
  fin_cases i <;> decide +kernel

/-- Actual original F-vector from the complete independently checked stage vectors. -/
theorem sevenConeGraphFActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=25) sevenConeLitF v = sevenF (fun j : Fin 37 => x j.val) 1 (x 5) (x 73) (x 74) := by
  have h21 : v 21=x 21 := sevenConeGraphInputActual x v hg 21
  have h22 : v 22=x 22 := sevenConeGraphInputActual x v hg 22
  have h73 : v 73=x 73 := sevenConeGraphInputActual x v hg 73
  have h74 : v 74=x 74 := sevenConeGraphInputActual x v hg 74
  rw [sevenConeFActualVec x v hg]
  funext i
  rw [sevenConeAActualVec x v hg,
    sevenConeBActualVec x v hg,
    sevenConeOActualVec x v hg,
    sevenConeMMActualVec x v hg,
    sevenConeNNActualVec x v hg,
    sevenConeRRActualVec x v hg,
    sevenConeKKActualVec x v hg,
    sevenConeMActualVec x v hg,
    sevenConeRActualVec x v hg,
    sevenConeNActualVec x v hg,
    sevenConeKActualVec x v hg]
  have h21v : ((21 : Fin 37) : ℕ) = 21 := by decide +kernel
  have h22v : ((22 : Fin 37) : ℕ) = 22 := by decide +kernel
  simp only [sevenPadConv13,sevenPadConv9,sevenPadCross,sevenF,sevenFvec,h21,h22,h73,h74,h21v,h22v]

theorem sevenConeGraphGActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=21) sevenConeLitG v = sevenG (fun j : Fin 37 => x j.val) 1 (x 5) (x 73) (x 74) := by
  have h73 : v 73=x 73 := sevenConeGraphInputActual x v hg 73
  have h74 : v 74=x 74 := sevenConeGraphInputActual x v hg 74
  rw [sevenConeGActualVec x v hg]
  funext i
  rw [sevenConeBActualVec x v hg,
    sevenConePActualVec x v hg,
    sevenConeMActualVec x v hg,
    sevenConeRActualVec x v hg,
    sevenConeNActualVec x v hg,
    sevenConeKActualVec x v hg]
  simp only [sevenG,sevenGvec,h73,h74]

theorem sevenConeGraphYActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v) :
    sevenLiteralVec (n:=45) sevenConeLitY v =
      (fun i : Fin 45 => sevenY (fun j : Fin 37 => x j.val) 1 (x 5) (x 73) (x 74) ⟨i.val,by omega⟩) := by
  have h35 : v 35=x 35 := sevenConeGraphInputActual x v hg 35
  have h36 : v 36=x 36 := sevenConeGraphInputActual x v hg 36
  have h73 : v 73=x 73 := sevenConeGraphInputActual x v hg 73
  have h74 : v 74=x 74 := sevenConeGraphInputActual x v hg 74
  rw [sevenConeYActualVec x v hg]
  funext i
  rw [sevenConeFGActualVec x v hg,sevenConeTActualVec x v hg,sevenConeHActualVec x v hg,sevenConeGraphFActual x v hg,sevenConeGraphGActual x v hg]
  have h35v : ((35 : Fin 37) : ℕ) = 35 := by decide +kernel
  have h36v : ((36 : Fin 37) : ℕ) = 36 := by decide +kernel
  simp only [sevenY,slotConvolution,convCoeff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,padSlots,zeroPad,h35,h36,h73,h74,h35v,h36v]

/-- Actual original residual endpoint for every one of the 36 archived
graph outputs, at the original physical coordinate. -/
theorem sevenConeGraphResidualActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenConeOps x v)
    (i : Fin 36) :
    v (sevenConeEnds[i.val]!) =
      sevenY (fun j : Fin 37 => x j.val) 1 (x 5) (x 73) (x 74) ⟨sevenGraphActiveIndex i,by have := sevenGraphActiveIndex_lt i; omega⟩
        - x (i.val+37) := by
  have hs := congrFun (sevenConeresidualActualVec x v hg) i
  have he := sevenConeResidualEndActual v i
  change sevenLiteralVec (n:=36) sevenConeLitresidual v i = v (sevenConeEnds[i.val]!) at he
  rw [←he,hs]
  have hy := congrFun (sevenConeGraphYActual x v hg)
    (⟨sevenGraphActiveIndex i,sevenGraphActiveIndex_lt i⟩ : Fin 45)
  change sevenRawValue sevenConeLitY[(sevenGraphActiveIndex i)]! v =
    sevenY (fun j : Fin 37 => x j.val) 1 (x 5) (x 73) (x 74) ⟨sevenGraphActiveIndex i,by have := sevenGraphActiveIndex_lt i; omega⟩ at hy
  rw [hy]
  have hin := sevenConeGraphInputActual x v hg (⟨i.val+37,by omega⟩ : Fin 75)
  change v (i.val+37)=x (i.val+37) at hin
  rw [hin]

#print axioms sevenConeGraphFActual
#print axioms sevenConeGraphGActual
#print axioms sevenConeGraphYActual
#print axioms sevenConeGraphResidualActual

end
end ChapterSixVolume
end

-- SevenDirectConePhysical.lean
section
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Exact first-cone graph-to-physical circuit consumer. The hypotheses are
the original numerical chart's scale, target input, guard and residual
obligations at the original archived graph nodes. In particular this is not
an existence theorem for a root satisfying those obligations. -/
theorem sevenConeGraphComputes (c γ Ω ξ : ℝ) (x v : ℕ → ℝ) (b : Fin 45 → ℝ)
    (hgraph : GraphRealizes sevenConeOps x v)
    (hΩ : Ω ≠ 0) (hξ : ξ ≠ 0) (hx5 : x 5 = ξ)
    (htop : b 44 = 1 ∧ b 43 = 0 ∧ b 42 = 0 ∧ b 41 = 1 ∧ b 39 = Ω)
    (htau : x 73 = sevenNormTau γ (ξ/Ω) 1)
    (hrho : x 74 = sevenNormRho c γ (ξ/Ω) 1)
    (htarget : ∀ j : Fin 36, x (j.val+37) =
      sevenNormSlots (ξ/Ω) 1 b ⟨sevenGraphActiveIndex j, sevenGraphActiveIndex_lt j⟩)
    (hguard : v (sevenConeEnds[36]!) ≠ 0)
    (hkap : 0 < v 21)
    (hres : ∀ j : Fin 36, v (sevenConeEnds[j.val]!) = 0) :
    Computes (inputs ℝ) 7 (decodeSlots ((X:P)^2+C c) (C γ*X) b) := by
  have h0v : ((0 : Fin 37) : ℕ) = 0 := by decide +kernel
  have h4v : ((4 : Fin 37) : ℕ) = 4 := by decide +kernel
  have h5v : ((5 : Fin 37) : ℕ) = 5 := by decide +kernel
  have h21v : ((21 : Fin 37) : ℕ) = 21 := by decide +kernel
  apply sevenFirstConePhysical c γ Ω ξ (fun j : Fin 37 => x j.val) b hΩ hξ
  · exact hx5
  · exact htop
  · rw [h0v,h4v,h5v,← sevenConeGuardActual x v hgraph]
    exact hguard
  · simpa only [sevenConeKappaActual x v hgraph,h21v] using hkap
  · intro i hi
    obtain ⟨j,hj⟩ := sevenGraphActiveIndex_coverage i hi
    have h := sevenConeGraphResidualActual x v hgraph j
    rw [hres j] at h
    have he := sub_eq_zero.mp h.symm
    rw [htarget j] at he
    have h45 : (⟨sevenGraphActiveIndex j,sevenGraphActiveIndex_lt j⟩ : Fin 45) = i :=
      Fin.ext hj
    have h46 : (⟨sevenGraphActiveIndex j,by have := sevenGraphActiveIndex_lt j; omega⟩ : Fin 46) =
        ⟨i.val,by omega⟩ := Fin.ext hj
    simpa only [htau,hrho,h45,h46,h5v] using he

#print axioms sevenConeGraphComputes
end
end ChapterSixVolume
end

-- SevenDirectCubeAssembly.lean
section
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
/-- Actual original F-vector from the complete independently checked stage vectors. -/
theorem sevenCubeGraphFActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=25) sevenCubeLitF v = sevenF (fun j : Fin 37 => x j.val) (x 5) (x 38) 1 (x 37) := by
  have h21 : v 21=x 21 := sevenCubeGraphInputActual x v hg 21
  have h22 : v 22=x 22 := sevenCubeGraphInputActual x v hg 22
  have h37 : v 37=x 37 := sevenCubeGraphInputActual x v hg 37
  rw [sevenCubeFActualVec x v hg]
  funext i
  rw [sevenCubeAActualVec x v hg,
    sevenCubeBActualVec x v hg,
    sevenCubeOActualVec x v hg,
    sevenCubeMMActualVec x v hg,
    sevenCubeNNActualVec x v hg,
    sevenCubeRRActualVec x v hg,
    sevenCubeKKActualVec x v hg,
    sevenCubeMActualVec x v hg,
    sevenCubeRActualVec x v hg,
    sevenCubeNActualVec x v hg,
    sevenCubeKActualVec x v hg]
  have h21v : ((21 : Fin 37) : ℕ) = 21 := by decide +kernel
  have h22v : ((22 : Fin 37) : ℕ) = 22 := by decide +kernel
  simp only [sevenPadConv13,sevenPadConv9,sevenPadCross,sevenF,sevenFvec,h21,h22,h37,h21v,h22v]

theorem sevenCubeGraphGActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=21) sevenCubeLitG v = sevenG (fun j : Fin 37 => x j.val) (x 5) (x 38) 1 (x 37) := by
  have h37 : v 37=x 37 := sevenCubeGraphInputActual x v hg 37
  rw [sevenCubeGActualVec x v hg]
  funext i
  rw [sevenCubeBActualVec x v hg,
    sevenCubePActualVec x v hg,
    sevenCubeMActualVec x v hg,
    sevenCubeRActualVec x v hg,
    sevenCubeNActualVec x v hg,
    sevenCubeKActualVec x v hg]
  simp only [sevenG,sevenGvec,h37]

theorem sevenCubeGraphYActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=45) sevenCubeLitY v =
      (fun i : Fin 45 => sevenY (fun j : Fin 37 => x j.val) (x 5) (x 38) 1 (x 37) ⟨i.val,by omega⟩) := by
  have h35 : v 35=x 35 := sevenCubeGraphInputActual x v hg 35
  have h36 : v 36=x 36 := sevenCubeGraphInputActual x v hg 36
  have h37 : v 37=x 37 := sevenCubeGraphInputActual x v hg 37
  rw [sevenCubeYActualVec x v hg]
  funext i
  rw [sevenCubeFGActualVec x v hg,sevenCubeTActualVec x v hg,sevenCubeHActualVec x v hg,sevenCubeGraphFActual x v hg,sevenCubeGraphGActual x v hg]
  have h35v : ((35 : Fin 37) : ℕ) = 35 := by decide +kernel
  have h36v : ((36 : Fin 37) : ℕ) = 36 := by decide +kernel
  simp only [sevenY,slotConvolution,convCoeff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,padSlots,zeroPad,h35,h36,h37,h35v,h36v]

/-- Actual original residual endpoint for every one of the 36 archived
graph outputs, at the original physical coordinate. -/
theorem sevenCubeGraphResidualActual (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v)
    (i : Fin 36) :
    v (sevenCubeEnds[i.val]!) =
      sevenY (fun j : Fin 37 => x j.val) (x 5) (x 38) 1 (x 37) ⟨sevenGraphActiveIndex i,by have := sevenGraphActiveIndex_lt i; omega⟩
        - x (i.val+39) := by
  have hs := congrFun (sevenCuberesidualActualVec x v hg) i
  have he := sevenCubeResidualEndActual v i
  change sevenLiteralVec (n:=36) sevenCubeLitresidual v i = v (sevenCubeEnds[i.val]!) at he
  rw [←he,hs]
  have hy := congrFun (sevenCubeGraphYActual x v hg)
    (⟨sevenGraphActiveIndex i,sevenGraphActiveIndex_lt i⟩ : Fin 45)
  change sevenRawValue sevenCubeLitY[(sevenGraphActiveIndex i)]! v =
    sevenY (fun j : Fin 37 => x j.val) (x 5) (x 38) 1 (x 37) ⟨sevenGraphActiveIndex i,by have := sevenGraphActiveIndex_lt i; omega⟩ at hy
  rw [hy]
  have hin := sevenCubeGraphInputActual x v hg (⟨i.val+39,by omega⟩ : Fin 75)
  change v (i.val+39)=x (i.val+39) at hin
  rw [hin]

#print axioms sevenCubeGraphFActual
#print axioms sevenCubeGraphGActual
#print axioms sevenCubeGraphYActual
#print axioms sevenCubeGraphResidualActual

end
end ChapterSixVolume
end

-- SevenDirectCubePhysical.lean
section
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Actual original central-rectangle graph to seven-product circuit.
Only the original residual/guard and parameter coordinate hypotheses remain. -/
theorem sevenCubeGraphComputes (c γ Ω s : ℝ) (x v : ℕ → ℝ) (b : Fin 45 → ℝ)
    (hgraph : GraphRealizes sevenCubeOps x v)
    (hs : 0 < s) (hγ : γ^2=1) (hx5 : x 5 = s^3)
    (htop : b 44 = 1 ∧ b 43 = 0 ∧ b 42 = 0 ∧ b 41 = 1 ∧ b 39 = Ω)
    (hrho : x 37 = -c*s^2) (hxi : x 38 = Ω*s^5)
    (htarget : ∀ j : Fin 36, x (j.val+39) =
      sevenNormSlots (s^2) (s^3) b ⟨sevenGraphActiveIndex j, sevenGraphActiveIndex_lt j⟩)
    (hguard : v (sevenCubeEnds[36]!) ≠ 0)
    (hkap : 0 < v 21)
    (hres : ∀ j : Fin 36, v (sevenCubeEnds[j.val]!) = 0) :
    Computes (inputs ℝ) 7 (decodeSlots ((X:P)^2+C c) (C γ*X) b) := by
  have h0v : ((0 : Fin 37) : ℕ) = 0 := by decide +kernel
  have h4v : ((4 : Fin 37) : ℕ) = 4 := by decide +kernel
  have h5v : ((5 : Fin 37) : ℕ) = 5 := by decide +kernel
  have h21v : ((21 : Fin 37) : ℕ) = 21 := by decide +kernel
  apply sevenCentralPhysical c γ Ω s (fun j : Fin 37 => x j.val) b hs hγ
  · exact hx5
  · exact htop
  · rw [h0v,h4v,h5v,← hxi,← sevenCubeGuardActual x v hgraph]
    exact hguard
  · simpa only [sevenCubeKappaActual x v hgraph,h21v] using hkap
  · intro i hi
    obtain ⟨j,hj⟩ := sevenGraphActiveIndex_coverage i hi
    have h := sevenCubeGraphResidualActual x v hgraph j
    rw [hres j] at h
    have he := sub_eq_zero.mp h.symm
    rw [htarget j] at he
    have h45 : (⟨sevenGraphActiveIndex j,sevenGraphActiveIndex_lt j⟩ : Fin 45) = i :=
      Fin.ext hj
    have h46 : (⟨sevenGraphActiveIndex j,by have := sevenGraphActiveIndex_lt j; omega⟩ : Fin 46) =
        ⟨i.val,by omega⟩ := Fin.ext hj
    simpa only [hrho,hxi,h45,h46,h5v] using he

#print axioms sevenCubeGraphComputes
end
end ChapterSixVolume
end
