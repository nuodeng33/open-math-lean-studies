import JetWords.Slim.Core
import JetWords.Slim.V04.Checked05

namespace JetWords.Slim.V04.Checked
set_option maxRecDepth 72000
set_option maxHeartbeats 0
set_option exponentiation.threshold 5500000

private def trial1920 := before m xs sevenCubeOps 1920
private noncomputable def tab1920 : List Packed := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (proposeLive ``JetWords.Slim.V04.m m trial1920 320 [1603,1605,1609,1611,1613,1615,1617,1619,1621,1623,1625,1627,1629,1631,1633,1635,1637,1639,1641,1643,1645,1647,1649,1651,1653,1655,1657,1659,1661,1663,1667,1669,1673,1675,1679,1681,1685,1687,1689,1691,1693,1694,1695,1697,1699,1703,1705,1707,1709,1711,1713,1715,1717,1719,1721,1723,1725,1727,1729,1731,1733,1735,1737,1739,1741,1743,1745,1747,1749,1751,1753,1755,1757,1758,1759,1761,1763,1767,1769,1773,1775,1779,1781,1785,1787,1789,1791,1793,1797,1799,1801,1803,1805,1807,1809,1811,1813,1815,1817,1819,1821,1823,1825,1827,1829,1831,1833,1835,1837,1839,1841,1843,1845,1849,1851,1853,1855,1857,1861,1863,1867,1869,1873,1875,1879,1881,1883,1885,1887,1891,1893,1895,1897,1899,1901,1903,1905,1907,1909,1911,1913,1915,1917,1919])
private noncomputable def ref1920 : State := ⟨1920, tab1920, true⟩

noncomputable def raw1632 := block m xs sevenCubeOps 1600 32 s1600
noncomputable def s1632 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1600 ``raw1632 ``ref1920 1632 32 [1603,1605,1609,1611,1613,1615,1617,1619,1621,1623,1625,1627,1629,1631])

private theorem part1632 : block m xs sevenCubeOps 1600 32 s1600 = s1632 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1632 : before m xs sevenCubeOps 1632 = s1632 :=
  join checked1600 part1632

noncomputable def raw1664 := block m xs sevenCubeOps 1632 32 s1632
noncomputable def s1664 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1632 ``raw1664 ``ref1920 1664 32 [1633,1635,1637,1639,1641,1643,1645,1647,1649,1651,1653,1655,1657,1659,1661,1663])

private theorem part1664 : block m xs sevenCubeOps 1632 32 s1632 = s1664 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1664 : before m xs sevenCubeOps 1664 = s1664 :=
  join checked1632 part1664

noncomputable def raw1696 := block m xs sevenCubeOps 1664 32 s1664
noncomputable def s1696 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1664 ``raw1696 ``ref1920 1696 32 [1667,1669,1673,1675,1679,1681,1685,1687,1689,1691,1693,1694,1695])

private theorem part1696 : block m xs sevenCubeOps 1664 32 s1664 = s1696 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1696 : before m xs sevenCubeOps 1696 = s1696 :=
  join checked1664 part1696

noncomputable def raw1728 := block m xs sevenCubeOps 1696 32 s1696
noncomputable def s1728 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1696 ``raw1728 ``ref1920 1728 32 [1697,1699,1703,1705,1707,1709,1711,1713,1715,1717,1719,1721,1723,1725,1727])

private theorem part1728 : block m xs sevenCubeOps 1696 32 s1696 = s1728 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1728 : before m xs sevenCubeOps 1728 = s1728 :=
  join checked1696 part1728

noncomputable def raw1760 := block m xs sevenCubeOps 1728 32 s1728
noncomputable def s1760 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1728 ``raw1760 ``ref1920 1760 32 [1729,1731,1733,1735,1737,1739,1741,1743,1745,1747,1749,1751,1753,1755,1757,1758,1759])

private theorem part1760 : block m xs sevenCubeOps 1728 32 s1728 = s1760 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1760 : before m xs sevenCubeOps 1760 = s1760 :=
  join checked1728 part1760

noncomputable def raw1792 := block m xs sevenCubeOps 1760 32 s1760
noncomputable def s1792 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1760 ``raw1792 ``ref1920 1792 32 [1761,1763,1767,1769,1773,1775,1779,1781,1785,1787,1789,1791])

private theorem part1792 : block m xs sevenCubeOps 1760 32 s1760 = s1792 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1792 : before m xs sevenCubeOps 1792 = s1792 :=
  join checked1760 part1792

noncomputable def raw1824 := block m xs sevenCubeOps 1792 32 s1792
noncomputable def s1824 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1792 ``raw1824 ``ref1920 1824 32 [1793,1797,1799,1801,1803,1805,1807,1809,1811,1813,1815,1817,1819,1821,1823])

private theorem part1824 : block m xs sevenCubeOps 1792 32 s1792 = s1824 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1824 : before m xs sevenCubeOps 1824 = s1824 :=
  join checked1792 part1824

noncomputable def raw1856 := block m xs sevenCubeOps 1824 32 s1824
noncomputable def s1856 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1824 ``raw1856 ``ref1920 1856 32 [1825,1827,1829,1831,1833,1835,1837,1839,1841,1843,1845,1849,1851,1853,1855])

private theorem part1856 : block m xs sevenCubeOps 1824 32 s1824 = s1856 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1856 : before m xs sevenCubeOps 1856 = s1856 :=
  join checked1824 part1856

noncomputable def raw1888 := block m xs sevenCubeOps 1856 32 s1856
noncomputable def s1888 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1856 ``raw1888 ``ref1920 1888 32 [1857,1861,1863,1867,1869,1873,1875,1879,1881,1883,1885,1887])

private theorem part1888 : block m xs sevenCubeOps 1856 32 s1856 = s1888 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1888 : before m xs sevenCubeOps 1888 = s1888 :=
  join checked1856 part1888

noncomputable def raw1920 := block m xs sevenCubeOps 1888 32 s1888
noncomputable def s1920 : State := by
  run_tac Lean.Elab.Tactic.closeMainGoal `quoteData (carryLive ``s1888 ``raw1920 ``ref1920 1920 32 [1891,1893,1895,1897,1899,1901,1903,1905,1907,1909,1911,1913,1915,1917,1919])

private theorem part1920 : block m xs sevenCubeOps 1888 32 s1888 = s1920 := by
  apply block_eq
  · decide +kernel
  · decide +kernel
  · rfl

theorem checked1920 : before m xs sevenCubeOps 1920 = s1920 :=
  join checked1888 part1920

#print axioms checked1920
end JetWords.Slim.V04.Checked
