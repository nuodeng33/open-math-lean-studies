import JetWords.Slim.Core
import JetWords.Slim.V02.Checked03

namespace JetWords.Slim.V02.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial2107 := before m xs sevenCubeOps 2107
private noncomputable def tab2107 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V02.m m trial2107 557 [1563,1567,1587,1591,1593,1597,1599,1603,1605,1609,1611,1613,1615,1617,1619,1621,1623,1625,1627,1629,1657,1661,1663,1667,1669,1673,1675,1679,1681,1685,1687,1691,1693,1697,1699,1703,1705,1707,1709,1741,1743,1745,1747,1749,1751,1755,1757,1761,1763,1767,1769,1773,1775,1779,1781,1783,1785,1787,1825,1827,1829,1831,1833,1835,1837,1839,1841,1843,1845,1849,1851,1855,1857,1861,1863,1865,1867,1911,1913,1915,1917,1919,1921,1923,1925,1927,1929,1931,1933,1935,1937,1939,1941,1943,1945,1946,1947,1993,1995,1997,1999,2001,2003,2005,2007,2009,2011,2013,2015,2017,2019,2021,2023,2025,2027,2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106])
private noncomputable def ref2107 : State := ⟨2107, tab2107, true⟩

noncomputable def raw1630 := block m xs sevenCubeOps 1550 80 s1550
noncomputable def s1630 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1550 ``raw1630 ``ref2107 1630 80 [1563,1567,1587,1591,1593,1597,1599,1603,1605,1609,1611,1613,1615,1617,1619,1621,1623,1625,1627,1629])

private theorem part1630 : block m xs sevenCubeOps 1550 80 s1550 = s1630 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1630 : before m xs sevenCubeOps 1630 = s1630 :=
  join checked1550 part1630

noncomputable def raw1710 := block m xs sevenCubeOps 1630 80 s1630
noncomputable def s1710 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1630 ``raw1710 ``ref2107 1710 80 [1657,1661,1663,1667,1669,1673,1675,1679,1681,1685,1687,1691,1693,1697,1699,1703,1705,1707,1709])

private theorem part1710 : block m xs sevenCubeOps 1630 80 s1630 = s1710 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1710 : before m xs sevenCubeOps 1710 = s1710 :=
  join checked1630 part1710

noncomputable def raw1788 := block m xs sevenCubeOps 1710 78 s1710
noncomputable def s1788 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1710 ``raw1788 ``ref2107 1788 78 [1741,1743,1745,1747,1749,1751,1755,1757,1761,1763,1767,1769,1773,1775,1779,1781,1783,1785,1787])

private theorem part1788 : block m xs sevenCubeOps 1710 78 s1710 = s1788 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1788 : before m xs sevenCubeOps 1788 = s1788 :=
  join checked1710 part1788

noncomputable def raw1868 := block m xs sevenCubeOps 1788 80 s1788
noncomputable def s1868 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1788 ``raw1868 ``ref2107 1868 80 [1825,1827,1829,1831,1833,1835,1837,1839,1841,1843,1845,1849,1851,1855,1857,1861,1863,1865,1867])

private theorem part1868 : block m xs sevenCubeOps 1788 80 s1788 = s1868 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1868 : before m xs sevenCubeOps 1868 = s1868 :=
  join checked1788 part1868

noncomputable def raw1948 := block m xs sevenCubeOps 1868 80 s1868
noncomputable def s1948 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1868 ``raw1948 ``ref2107 1948 80 [1911,1913,1915,1917,1919,1921,1923,1925,1927,1929,1931,1933,1935,1937,1939,1941,1943,1945,1946,1947])

private theorem part1948 : block m xs sevenCubeOps 1868 80 s1868 = s1948 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1948 : before m xs sevenCubeOps 1948 = s1948 :=
  join checked1868 part1948

noncomputable def raw2028 := block m xs sevenCubeOps 1948 80 s1948
noncomputable def s2028 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1948 ``raw2028 ``ref2107 2028 80 [1993,1995,1997,1999,2001,2003,2005,2007,2009,2011,2013,2015,2017,2019,2021,2023,2025,2027])

private theorem part2028 : block m xs sevenCubeOps 1948 80 s1948 = s2028 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2028 : before m xs sevenCubeOps 2028 = s2028 :=
  join checked1948 part2028

noncomputable def raw2107 := block m xs sevenCubeOps 2028 79 s2028
noncomputable def s2107 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s2028 ``raw2107 ``ref2107 2107 79 [2071,2072,2073,2074,2075,2076,2077,2078,2079,2080,2081,2082,2083,2084,2085,2086,2087,2088,2089,2090,2091,2092,2093,2094,2095,2096,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106])

private theorem part2107 : block m xs sevenCubeOps 2028 79 s2028 = s2107 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked2107 : before m xs sevenCubeOps 2107 = s2107 :=
  join checked2028 part2107

#print axioms checked2107
end JetWords.Slim.V02.Checked
