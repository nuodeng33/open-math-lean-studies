import SevenNormThenRingPilot

-- SevenDirectCubeFGMergedPart03.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeFGRow20 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[20]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (20:ℕ) := by
  change v 1943 = _
  have h1943 := hg 1943 (.add 1901 1942) (by decide +kernel)
  have h1942 := hg 1942 (.mul 37 1940) (by decide +kernel)
  have h1940 := hg 1940 (.mul 33 304) (by decide +kernel)
  have h1901 := hg 1901 (.add 1855 1900) (by decide +kernel)
  have h1900 := hg 1900 (.mul 945 969) (by decide +kernel)
  have h1855 := hg 1855 (.add 1847 1854) (by decide +kernel)
  have h1854 := hg 1854 (.mul 37 1852) (by decide +kernel)
  have h1852 := hg 1852 (.mul 302 971) (by decide +kernel)
  have h1847 := hg 1847 (.add 1811 1846) (by decide +kernel)
  have h1846 := hg 1846 (.mul 33 302) (by decide +kernel)
  have h1811 := hg 1811 (.add 1767 1810) (by decide +kernel)
  have h1810 := hg 1810 (.mul 944 970) (by decide +kernel)
  have h1767 := hg 1767 (.add 1759 1766) (by decide +kernel)
  have h1766 := hg 1766 (.mul 37 1764) (by decide +kernel)
  have h1764 := hg 1764 (.mul 942 973) (by decide +kernel)
  have h1759 := hg 1759 (.add 1721 1758) (by decide +kernel)
  have h1758 := hg 1758 (.mul 942 971) (by decide +kernel)
  have h1721 := hg 1721 (.add 1679 1720) (by decide +kernel)
  have h1720 := hg 1720 (.mul 940 972) (by decide +kernel)
  have h1679 := hg 1679 (.add 1671 1678) (by decide +kernel)
  have h1678 := hg 1678 (.mul 37 1676) (by decide +kernel)
  have h1676 := hg 1676 (.mul 938 975) (by decide +kernel)
  have h1671 := hg 1671 (.add 1631 1670) (by decide +kernel)
  have h1670 := hg 1670 (.mul 938 973) (by decide +kernel)
  have h1631 := hg 1631 (.add 1591 1630) (by decide +kernel)
  have h1630 := hg 1630 (.mul 936 974) (by decide +kernel)
  have h1591 := hg 1591 (.add 1583 1590) (by decide +kernel)
  have h1590 := hg 1590 (.mul 37 1588) (by decide +kernel)
  have h1588 := hg 1588 (.mul 934 977) (by decide +kernel)
  have h1583 := hg 1583 (.add 1541 1582) (by decide +kernel)
  have h1582 := hg 1582 (.mul 934 975) (by decide +kernel)
  have h1541 := hg 1541 (.add 1503 1540) (by decide +kernel)
  have h1540 := hg 1540 (.mul 956 976) (by decide +kernel)
  have h1503 := hg 1503 (.add 1495 1502) (by decide +kernel)
  have h1502 := hg 1502 (.mul 37 1500) (by decide +kernel)
  have h1500 := hg 1500 (.mul 888 930) (by decide +kernel)
  have h1495 := hg 1495 (.add 1451 1494) (by decide +kernel)
  have h1494 := hg 1494 (.mul 930 977) (by decide +kernel)
  have h1451 := hg 1451 (.add 1415 1450) (by decide +kernel)
  have h1450 := hg 1450 (.mul 955 978) (by decide +kernel)
  have h1415 := hg 1415 (.add 1407 1414) (by decide +kernel)
  have h1414 := hg 1414 (.mul 37 1412) (by decide +kernel)
  have h1412 := hg 1412 (.mul 892 954) (by decide +kernel)
  have h1407 := hg 1407 (.add 1361 1406) (by decide +kernel)
  have h1406 := hg 1406 (.mul 888 954) (by decide +kernel)
  have h1361 := hg 1361 (.add 1327 1360) (by decide +kernel)
  have h1360 := hg 1360 (.mul 953 979) (by decide +kernel)
  have h1327 := hg 1327 (.add 1319 1326) (by decide +kernel)
  have h1326 := hg 1326 (.mul 37 1324) (by decide +kernel)
  have h1324 := hg 1324 (.mul 762 952) (by decide +kernel)
  have h1319 := hg 1319 (.add 1271 1318) (by decide +kernel)
  have h1318 := hg 1318 (.mul 892 952) (by decide +kernel)
  have h1271 := hg 1271 (.add 1239 1270) (by decide +kernel)
  have h1270 := hg 1270 (.mul 894 951) (by decide +kernel)
  have h1239 := hg 1239 (.add 1231 1238) (by decide +kernel)
  have h1238 := hg 1238 (.mul 37 1236) (by decide +kernel)
  have h1236 := hg 1236 (.mul 764 950) (by decide +kernel)
  have h1231 := hg 1231 (.add 1181 1230) (by decide +kernel)
  have h1230 := hg 1230 (.mul 762 950) (by decide +kernel)
  have h1181 := hg 1181 (.add 1143 1180) (by decide +kernel)
  have h1180 := hg 1180 (.mul 896 949) (by decide +kernel)
  have h1143 := hg 1143 (.add 1091 1142) (by decide +kernel)
  have h1142 := hg 1142 (.mul 764 948) (by decide +kernel)
  have h1091 := hg 1091 (.add 946 1090) (by decide +kernel)
  have h1090 := hg 1090 (.mul 765 947) (by decide +kernel)
  simp only [graphOpReal] at h1943 h1942 h1940 h1901 h1900 h1855 h1854 h1852 h1847 h1846 h1811 h1810 h1767 h1766 h1764 h1759 h1758 h1721 h1720 h1679 h1678 h1676 h1671 h1670 h1631 h1630 h1591 h1590 h1588 h1583 h1582 h1541 h1540 h1503 h1502 h1500 h1495 h1494 h1451 h1450 h1415 h1414 h1412 h1407 h1406 h1361 h1360 h1327 h1326 h1324 h1319 h1318 h1271 h1270 h1239 h1238 h1236 h1231 h1230 h1181 h1180 h1143 h1142 h1091 h1090
  simp only [h1943,h1942,h1940,h1901,h1900,h1855,h1854,h1852,h1847,h1846,h1811,h1810,h1767,h1766,h1764,h1759,h1758,h1721,h1720,h1679,h1678,h1676,h1671,h1670,h1631,h1630,h1591,h1590,h1588,h1583,h1582,h1541,h1540,h1503,h1502,h1500,h1495,h1494,h1451,h1450,h1415,h1414,h1412,h1407,h1406,h1361,h1360,h1327,h1326,h1324,h1319,h1318,h1271,h1270,h1239,h1238,h1236,h1231,h1230,h1181,h1180,h1143,h1142,h1091,h1090]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow21 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[21]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (21:ℕ) := by
  change v 1939 = _
  have h1939 := hg 1939 (.add 1903 1938) (by decide +kernel)
  have h1938 := hg 1938 (.mul 304 969) (by decide +kernel)
  have h1903 := hg 1903 (.add 1851 1902) (by decide +kernel)
  have h1902 := hg 1902 (.mul 33 945) (by decide +kernel)
  have h1851 := hg 1851 (.add 1813 1850) (by decide +kernel)
  have h1850 := hg 1850 (.mul 302 970) (by decide +kernel)
  have h1813 := hg 1813 (.add 1763 1812) (by decide +kernel)
  have h1812 := hg 1812 (.mul 944 971) (by decide +kernel)
  have h1763 := hg 1763 (.add 1723 1762) (by decide +kernel)
  have h1762 := hg 1762 (.mul 942 972) (by decide +kernel)
  have h1723 := hg 1723 (.add 1675 1722) (by decide +kernel)
  have h1722 := hg 1722 (.mul 940 973) (by decide +kernel)
  have h1675 := hg 1675 (.add 1633 1674) (by decide +kernel)
  have h1674 := hg 1674 (.mul 938 974) (by decide +kernel)
  have h1633 := hg 1633 (.add 1587 1632) (by decide +kernel)
  have h1632 := hg 1632 (.mul 936 975) (by decide +kernel)
  have h1587 := hg 1587 (.add 1543 1586) (by decide +kernel)
  have h1586 := hg 1586 (.mul 934 976) (by decide +kernel)
  have h1543 := hg 1543 (.add 1499 1542) (by decide +kernel)
  have h1542 := hg 1542 (.mul 956 977) (by decide +kernel)
  have h1499 := hg 1499 (.add 1453 1498) (by decide +kernel)
  have h1498 := hg 1498 (.mul 930 978) (by decide +kernel)
  have h1453 := hg 1453 (.add 1411 1452) (by decide +kernel)
  have h1452 := hg 1452 (.mul 888 955) (by decide +kernel)
  have h1411 := hg 1411 (.add 1363 1410) (by decide +kernel)
  have h1410 := hg 1410 (.mul 954 979) (by decide +kernel)
  have h1363 := hg 1363 (.add 1323 1362) (by decide +kernel)
  have h1362 := hg 1362 (.mul 892 953) (by decide +kernel)
  have h1323 := hg 1323 (.add 1273 1322) (by decide +kernel)
  have h1322 := hg 1322 (.mul 894 952) (by decide +kernel)
  have h1273 := hg 1273 (.add 1235 1272) (by decide +kernel)
  have h1272 := hg 1272 (.mul 762 951) (by decide +kernel)
  have h1235 := hg 1235 (.add 1183 1234) (by decide +kernel)
  have h1234 := hg 1234 (.mul 896 950) (by decide +kernel)
  have h1183 := hg 1183 (.add 1147 1182) (by decide +kernel)
  have h1182 := hg 1182 (.mul 764 949) (by decide +kernel)
  have h1147 := hg 1147 (.add 27 1146) (by decide +kernel)
  have h1146 := hg 1146 (.mul 765 948) (by decide +kernel)
  simp only [graphOpReal] at h1939 h1938 h1903 h1902 h1851 h1850 h1813 h1812 h1763 h1762 h1723 h1722 h1675 h1674 h1633 h1632 h1587 h1586 h1543 h1542 h1499 h1498 h1453 h1452 h1411 h1410 h1363 h1362 h1323 h1322 h1273 h1272 h1235 h1234 h1183 h1182 h1147 h1146
  simp only [h1939,h1938,h1903,h1902,h1851,h1850,h1813,h1812,h1763,h1762,h1723,h1722,h1675,h1674,h1633,h1632,h1587,h1586,h1543,h1542,h1499,h1498,h1453,h1452,h1411,h1410,h1363,h1362,h1323,h1322,h1273,h1272,h1235,h1234,h1183,h1182,h1147,h1146]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow22 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[22]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (22:ℕ) := by
  change v 1995 = _
  have h1995 := hg 1995 (.add 1949 1994) (by decide +kernel)
  have h1994 := hg 1994 (.mul 305 969) (by decide +kernel)
  have h1949 := hg 1949 (.add 1941 1948) (by decide +kernel)
  have h1948 := hg 1948 (.mul 37 1946) (by decide +kernel)
  have h1946 := hg 1946 (.mul 304 971) (by decide +kernel)
  have h1941 := hg 1941 (.add 1905 1940) (by decide +kernel)
  have h1940 := hg 1940 (.mul 33 304) (by decide +kernel)
  have h1905 := hg 1905 (.add 1861 1904) (by decide +kernel)
  have h1904 := hg 1904 (.mul 945 970) (by decide +kernel)
  have h1861 := hg 1861 (.add 1853 1860) (by decide +kernel)
  have h1860 := hg 1860 (.mul 37 1858) (by decide +kernel)
  have h1858 := hg 1858 (.mul 302 973) (by decide +kernel)
  have h1853 := hg 1853 (.add 1815 1852) (by decide +kernel)
  have h1852 := hg 1852 (.mul 302 971) (by decide +kernel)
  have h1815 := hg 1815 (.add 1773 1814) (by decide +kernel)
  have h1814 := hg 1814 (.mul 944 972) (by decide +kernel)
  have h1773 := hg 1773 (.add 1765 1772) (by decide +kernel)
  have h1772 := hg 1772 (.mul 37 1770) (by decide +kernel)
  have h1770 := hg 1770 (.mul 942 975) (by decide +kernel)
  have h1765 := hg 1765 (.add 1725 1764) (by decide +kernel)
  have h1764 := hg 1764 (.mul 942 973) (by decide +kernel)
  have h1725 := hg 1725 (.add 1685 1724) (by decide +kernel)
  have h1724 := hg 1724 (.mul 940 974) (by decide +kernel)
  have h1685 := hg 1685 (.add 1677 1684) (by decide +kernel)
  have h1684 := hg 1684 (.mul 37 1682) (by decide +kernel)
  have h1682 := hg 1682 (.mul 938 977) (by decide +kernel)
  have h1677 := hg 1677 (.add 1635 1676) (by decide +kernel)
  have h1676 := hg 1676 (.mul 938 975) (by decide +kernel)
  have h1635 := hg 1635 (.add 1597 1634) (by decide +kernel)
  have h1634 := hg 1634 (.mul 936 976) (by decide +kernel)
  have h1597 := hg 1597 (.add 1589 1596) (by decide +kernel)
  have h1596 := hg 1596 (.mul 37 1594) (by decide +kernel)
  have h1594 := hg 1594 (.mul 888 934) (by decide +kernel)
  have h1589 := hg 1589 (.add 1545 1588) (by decide +kernel)
  have h1588 := hg 1588 (.mul 934 977) (by decide +kernel)
  have h1545 := hg 1545 (.add 1509 1544) (by decide +kernel)
  have h1544 := hg 1544 (.mul 956 978) (by decide +kernel)
  have h1509 := hg 1509 (.add 1501 1508) (by decide +kernel)
  have h1508 := hg 1508 (.mul 37 1506) (by decide +kernel)
  have h1506 := hg 1506 (.mul 892 930) (by decide +kernel)
  have h1501 := hg 1501 (.add 1455 1500) (by decide +kernel)
  have h1500 := hg 1500 (.mul 888 930) (by decide +kernel)
  have h1455 := hg 1455 (.add 1421 1454) (by decide +kernel)
  have h1454 := hg 1454 (.mul 955 979) (by decide +kernel)
  have h1421 := hg 1421 (.add 1413 1420) (by decide +kernel)
  have h1420 := hg 1420 (.mul 37 1418) (by decide +kernel)
  have h1418 := hg 1418 (.mul 762 954) (by decide +kernel)
  have h1413 := hg 1413 (.add 1365 1412) (by decide +kernel)
  have h1412 := hg 1412 (.mul 892 954) (by decide +kernel)
  have h1365 := hg 1365 (.add 1333 1364) (by decide +kernel)
  have h1364 := hg 1364 (.mul 894 953) (by decide +kernel)
  have h1333 := hg 1333 (.add 1325 1332) (by decide +kernel)
  have h1332 := hg 1332 (.mul 37 1330) (by decide +kernel)
  have h1330 := hg 1330 (.mul 764 952) (by decide +kernel)
  have h1325 := hg 1325 (.add 1275 1324) (by decide +kernel)
  have h1324 := hg 1324 (.mul 762 952) (by decide +kernel)
  have h1275 := hg 1275 (.add 1237 1274) (by decide +kernel)
  have h1274 := hg 1274 (.mul 896 951) (by decide +kernel)
  have h1237 := hg 1237 (.add 1185 1236) (by decide +kernel)
  have h1236 := hg 1236 (.mul 764 950) (by decide +kernel)
  have h1185 := hg 1185 (.add 947 1184) (by decide +kernel)
  have h1184 := hg 1184 (.mul 765 949) (by decide +kernel)
  simp only [graphOpReal] at h1995 h1994 h1949 h1948 h1946 h1941 h1940 h1905 h1904 h1861 h1860 h1858 h1853 h1852 h1815 h1814 h1773 h1772 h1770 h1765 h1764 h1725 h1724 h1685 h1684 h1682 h1677 h1676 h1635 h1634 h1597 h1596 h1594 h1589 h1588 h1545 h1544 h1509 h1508 h1506 h1501 h1500 h1455 h1454 h1421 h1420 h1418 h1413 h1412 h1365 h1364 h1333 h1332 h1330 h1325 h1324 h1275 h1274 h1237 h1236 h1185 h1184
  simp only [h1995,h1994,h1949,h1948,h1946,h1941,h1940,h1905,h1904,h1861,h1860,h1858,h1853,h1852,h1815,h1814,h1773,h1772,h1770,h1765,h1764,h1725,h1724,h1685,h1684,h1682,h1677,h1676,h1635,h1634,h1597,h1596,h1594,h1589,h1588,h1545,h1544,h1509,h1508,h1506,h1501,h1500,h1455,h1454,h1421,h1420,h1418,h1413,h1412,h1365,h1364,h1333,h1332,h1330,h1325,h1324,h1275,h1274,h1237,h1236,h1185,h1184]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

end
end ChapterSixVolume
end

-- SevenDirectCubeFGMergedPart04.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeFGRow23 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[23]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (23:ℕ) := by
  change v 1997 = _
  have h1997 := hg 1997 (.add 1945 1996) (by decide +kernel)
  have h1996 := hg 1996 (.mul 33 305) (by decide +kernel)
  have h1945 := hg 1945 (.add 1907 1944) (by decide +kernel)
  have h1944 := hg 1944 (.mul 304 970) (by decide +kernel)
  have h1907 := hg 1907 (.add 1857 1906) (by decide +kernel)
  have h1906 := hg 1906 (.mul 945 971) (by decide +kernel)
  have h1857 := hg 1857 (.add 1817 1856) (by decide +kernel)
  have h1856 := hg 1856 (.mul 302 972) (by decide +kernel)
  have h1817 := hg 1817 (.add 1769 1816) (by decide +kernel)
  have h1816 := hg 1816 (.mul 944 973) (by decide +kernel)
  have h1769 := hg 1769 (.add 1727 1768) (by decide +kernel)
  have h1768 := hg 1768 (.mul 942 974) (by decide +kernel)
  have h1727 := hg 1727 (.add 1681 1726) (by decide +kernel)
  have h1726 := hg 1726 (.mul 940 975) (by decide +kernel)
  have h1681 := hg 1681 (.add 1637 1680) (by decide +kernel)
  have h1680 := hg 1680 (.mul 938 976) (by decide +kernel)
  have h1637 := hg 1637 (.add 1593 1636) (by decide +kernel)
  have h1636 := hg 1636 (.mul 936 977) (by decide +kernel)
  have h1593 := hg 1593 (.add 1547 1592) (by decide +kernel)
  have h1592 := hg 1592 (.mul 934 978) (by decide +kernel)
  have h1547 := hg 1547 (.add 1505 1546) (by decide +kernel)
  have h1546 := hg 1546 (.mul 888 956) (by decide +kernel)
  have h1505 := hg 1505 (.add 1457 1504) (by decide +kernel)
  have h1504 := hg 1504 (.mul 930 979) (by decide +kernel)
  have h1457 := hg 1457 (.add 1417 1456) (by decide +kernel)
  have h1456 := hg 1456 (.mul 892 955) (by decide +kernel)
  have h1417 := hg 1417 (.add 1367 1416) (by decide +kernel)
  have h1416 := hg 1416 (.mul 894 954) (by decide +kernel)
  have h1367 := hg 1367 (.add 1329 1366) (by decide +kernel)
  have h1366 := hg 1366 (.mul 762 953) (by decide +kernel)
  have h1329 := hg 1329 (.add 1277 1328) (by decide +kernel)
  have h1328 := hg 1328 (.mul 896 952) (by decide +kernel)
  have h1277 := hg 1277 (.add 1241 1276) (by decide +kernel)
  have h1276 := hg 1276 (.mul 764 951) (by decide +kernel)
  have h1241 := hg 1241 (.add 948 1240) (by decide +kernel)
  have h1240 := hg 1240 (.mul 765 950) (by decide +kernel)
  simp only [graphOpReal] at h1997 h1996 h1945 h1944 h1907 h1906 h1857 h1856 h1817 h1816 h1769 h1768 h1727 h1726 h1681 h1680 h1637 h1636 h1593 h1592 h1547 h1546 h1505 h1504 h1457 h1456 h1417 h1416 h1367 h1366 h1329 h1328 h1277 h1276 h1241 h1240
  simp only [h1997,h1996,h1945,h1944,h1907,h1906,h1857,h1856,h1817,h1816,h1769,h1768,h1727,h1726,h1681,h1680,h1637,h1636,h1593,h1592,h1547,h1546,h1505,h1504,h1457,h1456,h1417,h1416,h1367,h1366,h1329,h1328,h1277,h1276,h1241,h1240]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow24 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[24]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (24:ℕ) := by
  change v 2032 = _
  have h2032 := hg 2032 (.add 969 1999) (by decide +kernel)
  have h1999 := hg 1999 (.add 1955 1998) (by decide +kernel)
  have h1998 := hg 1998 (.mul 305 970) (by decide +kernel)
  have h1955 := hg 1955 (.add 1947 1954) (by decide +kernel)
  have h1954 := hg 1954 (.mul 37 1952) (by decide +kernel)
  have h1952 := hg 1952 (.mul 304 973) (by decide +kernel)
  have h1947 := hg 1947 (.add 1909 1946) (by decide +kernel)
  have h1946 := hg 1946 (.mul 304 971) (by decide +kernel)
  have h1909 := hg 1909 (.add 1867 1908) (by decide +kernel)
  have h1908 := hg 1908 (.mul 945 972) (by decide +kernel)
  have h1867 := hg 1867 (.add 1859 1866) (by decide +kernel)
  have h1866 := hg 1866 (.mul 37 1864) (by decide +kernel)
  have h1864 := hg 1864 (.mul 302 975) (by decide +kernel)
  have h1859 := hg 1859 (.add 1819 1858) (by decide +kernel)
  have h1858 := hg 1858 (.mul 302 973) (by decide +kernel)
  have h1819 := hg 1819 (.add 1779 1818) (by decide +kernel)
  have h1818 := hg 1818 (.mul 944 974) (by decide +kernel)
  have h1779 := hg 1779 (.add 1771 1778) (by decide +kernel)
  have h1778 := hg 1778 (.mul 37 1776) (by decide +kernel)
  have h1776 := hg 1776 (.mul 942 977) (by decide +kernel)
  have h1771 := hg 1771 (.add 1729 1770) (by decide +kernel)
  have h1770 := hg 1770 (.mul 942 975) (by decide +kernel)
  have h1729 := hg 1729 (.add 1691 1728) (by decide +kernel)
  have h1728 := hg 1728 (.mul 940 976) (by decide +kernel)
  have h1691 := hg 1691 (.add 1683 1690) (by decide +kernel)
  have h1690 := hg 1690 (.mul 37 1688) (by decide +kernel)
  have h1688 := hg 1688 (.mul 888 938) (by decide +kernel)
  have h1683 := hg 1683 (.add 1639 1682) (by decide +kernel)
  have h1682 := hg 1682 (.mul 938 977) (by decide +kernel)
  have h1639 := hg 1639 (.add 1603 1638) (by decide +kernel)
  have h1638 := hg 1638 (.mul 936 978) (by decide +kernel)
  have h1603 := hg 1603 (.add 1595 1602) (by decide +kernel)
  have h1602 := hg 1602 (.mul 37 1600) (by decide +kernel)
  have h1600 := hg 1600 (.mul 892 934) (by decide +kernel)
  have h1595 := hg 1595 (.add 1549 1594) (by decide +kernel)
  have h1594 := hg 1594 (.mul 888 934) (by decide +kernel)
  have h1549 := hg 1549 (.add 1515 1548) (by decide +kernel)
  have h1548 := hg 1548 (.mul 956 979) (by decide +kernel)
  have h1515 := hg 1515 (.add 1507 1514) (by decide +kernel)
  have h1514 := hg 1514 (.mul 37 1512) (by decide +kernel)
  have h1512 := hg 1512 (.mul 762 930) (by decide +kernel)
  have h1507 := hg 1507 (.add 1459 1506) (by decide +kernel)
  have h1506 := hg 1506 (.mul 892 930) (by decide +kernel)
  have h1459 := hg 1459 (.add 1427 1458) (by decide +kernel)
  have h1458 := hg 1458 (.mul 894 955) (by decide +kernel)
  have h1427 := hg 1427 (.add 1419 1426) (by decide +kernel)
  have h1426 := hg 1426 (.mul 37 1424) (by decide +kernel)
  have h1424 := hg 1424 (.mul 764 954) (by decide +kernel)
  have h1419 := hg 1419 (.add 1369 1418) (by decide +kernel)
  have h1418 := hg 1418 (.mul 762 954) (by decide +kernel)
  have h1369 := hg 1369 (.add 1331 1368) (by decide +kernel)
  have h1368 := hg 1368 (.mul 896 953) (by decide +kernel)
  have h1331 := hg 1331 (.add 1279 1330) (by decide +kernel)
  have h1330 := hg 1330 (.mul 764 952) (by decide +kernel)
  have h1279 := hg 1279 (.add 949 1278) (by decide +kernel)
  have h1278 := hg 1278 (.mul 765 951) (by decide +kernel)
  simp only [graphOpReal] at h2032 h1999 h1998 h1955 h1954 h1952 h1947 h1946 h1909 h1908 h1867 h1866 h1864 h1859 h1858 h1819 h1818 h1779 h1778 h1776 h1771 h1770 h1729 h1728 h1691 h1690 h1688 h1683 h1682 h1639 h1638 h1603 h1602 h1600 h1595 h1594 h1549 h1548 h1515 h1514 h1512 h1507 h1506 h1459 h1458 h1427 h1426 h1424 h1419 h1418 h1369 h1368 h1331 h1330 h1279 h1278
  simp only [h2032,h1999,h1998,h1955,h1954,h1952,h1947,h1946,h1909,h1908,h1867,h1866,h1864,h1859,h1858,h1819,h1818,h1779,h1778,h1776,h1771,h1770,h1729,h1728,h1691,h1690,h1688,h1683,h1682,h1639,h1638,h1603,h1602,h1600,h1595,h1594,h1549,h1548,h1515,h1514,h1512,h1507,h1506,h1459,h1458,h1427,h1426,h1424,h1419,h1418,h1369,h1368,h1331,h1330,h1279,h1278]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow25 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[25]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (25:ℕ) := by
  change v 2033 = _
  have h2033 := hg 2033 (.add 33 2001) (by decide +kernel)
  have h2001 := hg 2001 (.add 1951 2000) (by decide +kernel)
  have h2000 := hg 2000 (.mul 305 971) (by decide +kernel)
  have h1951 := hg 1951 (.add 1911 1950) (by decide +kernel)
  have h1950 := hg 1950 (.mul 304 972) (by decide +kernel)
  have h1911 := hg 1911 (.add 1863 1910) (by decide +kernel)
  have h1910 := hg 1910 (.mul 945 973) (by decide +kernel)
  have h1863 := hg 1863 (.add 1821 1862) (by decide +kernel)
  have h1862 := hg 1862 (.mul 302 974) (by decide +kernel)
  have h1821 := hg 1821 (.add 1775 1820) (by decide +kernel)
  have h1820 := hg 1820 (.mul 944 975) (by decide +kernel)
  have h1775 := hg 1775 (.add 1731 1774) (by decide +kernel)
  have h1774 := hg 1774 (.mul 942 976) (by decide +kernel)
  have h1731 := hg 1731 (.add 1687 1730) (by decide +kernel)
  have h1730 := hg 1730 (.mul 940 977) (by decide +kernel)
  have h1687 := hg 1687 (.add 1641 1686) (by decide +kernel)
  have h1686 := hg 1686 (.mul 938 978) (by decide +kernel)
  have h1641 := hg 1641 (.add 1599 1640) (by decide +kernel)
  have h1640 := hg 1640 (.mul 888 936) (by decide +kernel)
  have h1599 := hg 1599 (.add 1551 1598) (by decide +kernel)
  have h1598 := hg 1598 (.mul 934 979) (by decide +kernel)
  have h1551 := hg 1551 (.add 1511 1550) (by decide +kernel)
  have h1550 := hg 1550 (.mul 892 956) (by decide +kernel)
  have h1511 := hg 1511 (.add 1461 1510) (by decide +kernel)
  have h1510 := hg 1510 (.mul 894 930) (by decide +kernel)
  have h1461 := hg 1461 (.add 1423 1460) (by decide +kernel)
  have h1460 := hg 1460 (.mul 762 955) (by decide +kernel)
  have h1423 := hg 1423 (.add 1371 1422) (by decide +kernel)
  have h1422 := hg 1422 (.mul 896 954) (by decide +kernel)
  have h1371 := hg 1371 (.add 1335 1370) (by decide +kernel)
  have h1370 := hg 1370 (.mul 764 953) (by decide +kernel)
  have h1335 := hg 1335 (.add 950 1334) (by decide +kernel)
  have h1334 := hg 1334 (.mul 765 952) (by decide +kernel)
  simp only [graphOpReal] at h2033 h2001 h2000 h1951 h1950 h1911 h1910 h1863 h1862 h1821 h1820 h1775 h1774 h1731 h1730 h1687 h1686 h1641 h1640 h1599 h1598 h1551 h1550 h1511 h1510 h1461 h1460 h1423 h1422 h1371 h1370 h1335 h1334
  simp only [h2033,h2001,h2000,h1951,h1950,h1911,h1910,h1863,h1862,h1821,h1820,h1775,h1774,h1731,h1730,h1687,h1686,h1641,h1640,h1599,h1598,h1551,h1550,h1511,h1510,h1461,h1460,h1423,h1422,h1371,h1370,h1335,h1334]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow26 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[26]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (26:ℕ) := by
  change v 2034 = _
  have h2034 := hg 2034 (.add 970 2003) (by decide +kernel)
  have h2003 := hg 2003 (.add 1961 2002) (by decide +kernel)
  have h2002 := hg 2002 (.mul 305 972) (by decide +kernel)
  have h1961 := hg 1961 (.add 1953 1960) (by decide +kernel)
  have h1960 := hg 1960 (.mul 37 1958) (by decide +kernel)
  have h1958 := hg 1958 (.mul 304 975) (by decide +kernel)
  have h1953 := hg 1953 (.add 1913 1952) (by decide +kernel)
  have h1952 := hg 1952 (.mul 304 973) (by decide +kernel)
  have h1913 := hg 1913 (.add 1873 1912) (by decide +kernel)
  have h1912 := hg 1912 (.mul 945 974) (by decide +kernel)
  have h1873 := hg 1873 (.add 1865 1872) (by decide +kernel)
  have h1872 := hg 1872 (.mul 37 1870) (by decide +kernel)
  have h1870 := hg 1870 (.mul 302 977) (by decide +kernel)
  have h1865 := hg 1865 (.add 1823 1864) (by decide +kernel)
  have h1864 := hg 1864 (.mul 302 975) (by decide +kernel)
  have h1823 := hg 1823 (.add 1785 1822) (by decide +kernel)
  have h1822 := hg 1822 (.mul 944 976) (by decide +kernel)
  have h1785 := hg 1785 (.add 1777 1784) (by decide +kernel)
  have h1784 := hg 1784 (.mul 37 1782) (by decide +kernel)
  have h1782 := hg 1782 (.mul 888 942) (by decide +kernel)
  have h1777 := hg 1777 (.add 1733 1776) (by decide +kernel)
  have h1776 := hg 1776 (.mul 942 977) (by decide +kernel)
  have h1733 := hg 1733 (.add 1697 1732) (by decide +kernel)
  have h1732 := hg 1732 (.mul 940 978) (by decide +kernel)
  have h1697 := hg 1697 (.add 1689 1696) (by decide +kernel)
  have h1696 := hg 1696 (.mul 37 1694) (by decide +kernel)
  have h1694 := hg 1694 (.mul 892 938) (by decide +kernel)
  have h1689 := hg 1689 (.add 1643 1688) (by decide +kernel)
  have h1688 := hg 1688 (.mul 888 938) (by decide +kernel)
  have h1643 := hg 1643 (.add 1609 1642) (by decide +kernel)
  have h1642 := hg 1642 (.mul 936 979) (by decide +kernel)
  have h1609 := hg 1609 (.add 1601 1608) (by decide +kernel)
  have h1608 := hg 1608 (.mul 37 1606) (by decide +kernel)
  have h1606 := hg 1606 (.mul 762 934) (by decide +kernel)
  have h1601 := hg 1601 (.add 1553 1600) (by decide +kernel)
  have h1600 := hg 1600 (.mul 892 934) (by decide +kernel)
  have h1553 := hg 1553 (.add 1521 1552) (by decide +kernel)
  have h1552 := hg 1552 (.mul 894 956) (by decide +kernel)
  have h1521 := hg 1521 (.add 1513 1520) (by decide +kernel)
  have h1520 := hg 1520 (.mul 37 1518) (by decide +kernel)
  have h1518 := hg 1518 (.mul 764 930) (by decide +kernel)
  have h1513 := hg 1513 (.add 1463 1512) (by decide +kernel)
  have h1512 := hg 1512 (.mul 762 930) (by decide +kernel)
  have h1463 := hg 1463 (.add 1425 1462) (by decide +kernel)
  have h1462 := hg 1462 (.mul 896 955) (by decide +kernel)
  have h1425 := hg 1425 (.add 1373 1424) (by decide +kernel)
  have h1424 := hg 1424 (.mul 764 954) (by decide +kernel)
  have h1373 := hg 1373 (.add 951 1372) (by decide +kernel)
  have h1372 := hg 1372 (.mul 765 953) (by decide +kernel)
  simp only [graphOpReal] at h2034 h2003 h2002 h1961 h1960 h1958 h1953 h1952 h1913 h1912 h1873 h1872 h1870 h1865 h1864 h1823 h1822 h1785 h1784 h1782 h1777 h1776 h1733 h1732 h1697 h1696 h1694 h1689 h1688 h1643 h1642 h1609 h1608 h1606 h1601 h1600 h1553 h1552 h1521 h1520 h1518 h1513 h1512 h1463 h1462 h1425 h1424 h1373 h1372
  simp only [h2034,h2003,h2002,h1961,h1960,h1958,h1953,h1952,h1913,h1912,h1873,h1872,h1870,h1865,h1864,h1823,h1822,h1785,h1784,h1782,h1777,h1776,h1733,h1732,h1697,h1696,h1694,h1689,h1688,h1643,h1642,h1609,h1608,h1606,h1601,h1600,h1553,h1552,h1521,h1520,h1518,h1513,h1512,h1463,h1462,h1425,h1424,h1373,h1372]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

end
end ChapterSixVolume
end

-- SevenDirectCubeFGMergedPart05.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeFGRow27 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[27]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (27:ℕ) := by
  change v 2035 = _
  have h2035 := hg 2035 (.add 971 2005) (by decide +kernel)
  have h2005 := hg 2005 (.add 1957 2004) (by decide +kernel)
  have h2004 := hg 2004 (.mul 305 973) (by decide +kernel)
  have h1957 := hg 1957 (.add 1915 1956) (by decide +kernel)
  have h1956 := hg 1956 (.mul 304 974) (by decide +kernel)
  have h1915 := hg 1915 (.add 1869 1914) (by decide +kernel)
  have h1914 := hg 1914 (.mul 945 975) (by decide +kernel)
  have h1869 := hg 1869 (.add 1825 1868) (by decide +kernel)
  have h1868 := hg 1868 (.mul 302 976) (by decide +kernel)
  have h1825 := hg 1825 (.add 1781 1824) (by decide +kernel)
  have h1824 := hg 1824 (.mul 944 977) (by decide +kernel)
  have h1781 := hg 1781 (.add 1735 1780) (by decide +kernel)
  have h1780 := hg 1780 (.mul 942 978) (by decide +kernel)
  have h1735 := hg 1735 (.add 1693 1734) (by decide +kernel)
  have h1734 := hg 1734 (.mul 888 940) (by decide +kernel)
  have h1693 := hg 1693 (.add 1645 1692) (by decide +kernel)
  have h1692 := hg 1692 (.mul 938 979) (by decide +kernel)
  have h1645 := hg 1645 (.add 1605 1644) (by decide +kernel)
  have h1644 := hg 1644 (.mul 892 936) (by decide +kernel)
  have h1605 := hg 1605 (.add 1555 1604) (by decide +kernel)
  have h1604 := hg 1604 (.mul 894 934) (by decide +kernel)
  have h1555 := hg 1555 (.add 1517 1554) (by decide +kernel)
  have h1554 := hg 1554 (.mul 762 956) (by decide +kernel)
  have h1517 := hg 1517 (.add 1465 1516) (by decide +kernel)
  have h1516 := hg 1516 (.mul 896 930) (by decide +kernel)
  have h1465 := hg 1465 (.add 1429 1464) (by decide +kernel)
  have h1464 := hg 1464 (.mul 764 955) (by decide +kernel)
  have h1429 := hg 1429 (.add 952 1428) (by decide +kernel)
  have h1428 := hg 1428 (.mul 765 954) (by decide +kernel)
  simp only [graphOpReal] at h2035 h2005 h2004 h1957 h1956 h1915 h1914 h1869 h1868 h1825 h1824 h1781 h1780 h1735 h1734 h1693 h1692 h1645 h1644 h1605 h1604 h1555 h1554 h1517 h1516 h1465 h1464 h1429 h1428
  simp only [h2035,h2005,h2004,h1957,h1956,h1915,h1914,h1869,h1868,h1825,h1824,h1781,h1780,h1735,h1734,h1693,h1692,h1645,h1644,h1605,h1604,h1555,h1554,h1517,h1516,h1465,h1464,h1429,h1428]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow28 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[28]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (28:ℕ) := by
  change v 2036 = _
  have h2036 := hg 2036 (.add 972 2007) (by decide +kernel)
  have h2007 := hg 2007 (.add 1967 2006) (by decide +kernel)
  have h2006 := hg 2006 (.mul 305 974) (by decide +kernel)
  have h1967 := hg 1967 (.add 1959 1966) (by decide +kernel)
  have h1966 := hg 1966 (.mul 37 1964) (by decide +kernel)
  have h1964 := hg 1964 (.mul 304 977) (by decide +kernel)
  have h1959 := hg 1959 (.add 1917 1958) (by decide +kernel)
  have h1958 := hg 1958 (.mul 304 975) (by decide +kernel)
  have h1917 := hg 1917 (.add 1879 1916) (by decide +kernel)
  have h1916 := hg 1916 (.mul 945 976) (by decide +kernel)
  have h1879 := hg 1879 (.add 1871 1878) (by decide +kernel)
  have h1878 := hg 1878 (.mul 37 1876) (by decide +kernel)
  have h1876 := hg 1876 (.mul 302 888) (by decide +kernel)
  have h1871 := hg 1871 (.add 1827 1870) (by decide +kernel)
  have h1870 := hg 1870 (.mul 302 977) (by decide +kernel)
  have h1827 := hg 1827 (.add 1791 1826) (by decide +kernel)
  have h1826 := hg 1826 (.mul 944 978) (by decide +kernel)
  have h1791 := hg 1791 (.add 1783 1790) (by decide +kernel)
  have h1790 := hg 1790 (.mul 37 1788) (by decide +kernel)
  have h1788 := hg 1788 (.mul 892 942) (by decide +kernel)
  have h1783 := hg 1783 (.add 1737 1782) (by decide +kernel)
  have h1782 := hg 1782 (.mul 888 942) (by decide +kernel)
  have h1737 := hg 1737 (.add 1703 1736) (by decide +kernel)
  have h1736 := hg 1736 (.mul 940 979) (by decide +kernel)
  have h1703 := hg 1703 (.add 1695 1702) (by decide +kernel)
  have h1702 := hg 1702 (.mul 37 1700) (by decide +kernel)
  have h1700 := hg 1700 (.mul 762 938) (by decide +kernel)
  have h1695 := hg 1695 (.add 1647 1694) (by decide +kernel)
  have h1694 := hg 1694 (.mul 892 938) (by decide +kernel)
  have h1647 := hg 1647 (.add 1615 1646) (by decide +kernel)
  have h1646 := hg 1646 (.mul 894 936) (by decide +kernel)
  have h1615 := hg 1615 (.add 1607 1614) (by decide +kernel)
  have h1614 := hg 1614 (.mul 37 1612) (by decide +kernel)
  have h1612 := hg 1612 (.mul 764 934) (by decide +kernel)
  have h1607 := hg 1607 (.add 1557 1606) (by decide +kernel)
  have h1606 := hg 1606 (.mul 762 934) (by decide +kernel)
  have h1557 := hg 1557 (.add 1519 1556) (by decide +kernel)
  have h1556 := hg 1556 (.mul 896 956) (by decide +kernel)
  have h1519 := hg 1519 (.add 1467 1518) (by decide +kernel)
  have h1518 := hg 1518 (.mul 764 930) (by decide +kernel)
  have h1467 := hg 1467 (.add 953 1466) (by decide +kernel)
  have h1466 := hg 1466 (.mul 765 955) (by decide +kernel)
  simp only [graphOpReal] at h2036 h2007 h2006 h1967 h1966 h1964 h1959 h1958 h1917 h1916 h1879 h1878 h1876 h1871 h1870 h1827 h1826 h1791 h1790 h1788 h1783 h1782 h1737 h1736 h1703 h1702 h1700 h1695 h1694 h1647 h1646 h1615 h1614 h1612 h1607 h1606 h1557 h1556 h1519 h1518 h1467 h1466
  simp only [h2036,h2007,h2006,h1967,h1966,h1964,h1959,h1958,h1917,h1916,h1879,h1878,h1876,h1871,h1870,h1827,h1826,h1791,h1790,h1788,h1783,h1782,h1737,h1736,h1703,h1702,h1700,h1695,h1694,h1647,h1646,h1615,h1614,h1612,h1607,h1606,h1557,h1556,h1519,h1518,h1467,h1466]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow29 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[29]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (29:ℕ) := by
  change v 2037 = _
  have h2037 := hg 2037 (.add 973 2009) (by decide +kernel)
  have h2009 := hg 2009 (.add 1963 2008) (by decide +kernel)
  have h2008 := hg 2008 (.mul 305 975) (by decide +kernel)
  have h1963 := hg 1963 (.add 1919 1962) (by decide +kernel)
  have h1962 := hg 1962 (.mul 304 976) (by decide +kernel)
  have h1919 := hg 1919 (.add 1875 1918) (by decide +kernel)
  have h1918 := hg 1918 (.mul 945 977) (by decide +kernel)
  have h1875 := hg 1875 (.add 1829 1874) (by decide +kernel)
  have h1874 := hg 1874 (.mul 302 978) (by decide +kernel)
  have h1829 := hg 1829 (.add 1787 1828) (by decide +kernel)
  have h1828 := hg 1828 (.mul 888 944) (by decide +kernel)
  have h1787 := hg 1787 (.add 1739 1786) (by decide +kernel)
  have h1786 := hg 1786 (.mul 942 979) (by decide +kernel)
  have h1739 := hg 1739 (.add 1699 1738) (by decide +kernel)
  have h1738 := hg 1738 (.mul 892 940) (by decide +kernel)
  have h1699 := hg 1699 (.add 1649 1698) (by decide +kernel)
  have h1698 := hg 1698 (.mul 894 938) (by decide +kernel)
  have h1649 := hg 1649 (.add 1611 1648) (by decide +kernel)
  have h1648 := hg 1648 (.mul 762 936) (by decide +kernel)
  have h1611 := hg 1611 (.add 1559 1610) (by decide +kernel)
  have h1610 := hg 1610 (.mul 896 934) (by decide +kernel)
  have h1559 := hg 1559 (.add 1523 1558) (by decide +kernel)
  have h1558 := hg 1558 (.mul 764 956) (by decide +kernel)
  have h1523 := hg 1523 (.add 954 1522) (by decide +kernel)
  have h1522 := hg 1522 (.mul 765 930) (by decide +kernel)
  simp only [graphOpReal] at h2037 h2009 h2008 h1963 h1962 h1919 h1918 h1875 h1874 h1829 h1828 h1787 h1786 h1739 h1738 h1699 h1698 h1649 h1648 h1611 h1610 h1559 h1558 h1523 h1522
  simp only [h2037,h2009,h2008,h1963,h1962,h1919,h1918,h1875,h1874,h1829,h1828,h1787,h1786,h1739,h1738,h1699,h1698,h1649,h1648,h1611,h1610,h1559,h1558,h1523,h1522]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow30 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[30]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (30:ℕ) := by
  change v 2038 = _
  have h2038 := hg 2038 (.add 974 2011) (by decide +kernel)
  have h2011 := hg 2011 (.add 1973 2010) (by decide +kernel)
  have h2010 := hg 2010 (.mul 305 976) (by decide +kernel)
  have h1973 := hg 1973 (.add 1965 1972) (by decide +kernel)
  have h1972 := hg 1972 (.mul 37 1970) (by decide +kernel)
  have h1970 := hg 1970 (.mul 304 888) (by decide +kernel)
  have h1965 := hg 1965 (.add 1921 1964) (by decide +kernel)
  have h1964 := hg 1964 (.mul 304 977) (by decide +kernel)
  have h1921 := hg 1921 (.add 1885 1920) (by decide +kernel)
  have h1920 := hg 1920 (.mul 945 978) (by decide +kernel)
  have h1885 := hg 1885 (.add 1877 1884) (by decide +kernel)
  have h1884 := hg 1884 (.mul 37 1882) (by decide +kernel)
  have h1882 := hg 1882 (.mul 302 892) (by decide +kernel)
  have h1877 := hg 1877 (.add 1831 1876) (by decide +kernel)
  have h1876 := hg 1876 (.mul 302 888) (by decide +kernel)
  have h1831 := hg 1831 (.add 1797 1830) (by decide +kernel)
  have h1830 := hg 1830 (.mul 944 979) (by decide +kernel)
  have h1797 := hg 1797 (.add 1789 1796) (by decide +kernel)
  have h1796 := hg 1796 (.mul 37 1794) (by decide +kernel)
  have h1794 := hg 1794 (.mul 762 942) (by decide +kernel)
  have h1789 := hg 1789 (.add 1741 1788) (by decide +kernel)
  have h1788 := hg 1788 (.mul 892 942) (by decide +kernel)
  have h1741 := hg 1741 (.add 1709 1740) (by decide +kernel)
  have h1740 := hg 1740 (.mul 894 940) (by decide +kernel)
  have h1709 := hg 1709 (.add 1701 1708) (by decide +kernel)
  have h1708 := hg 1708 (.mul 37 1706) (by decide +kernel)
  have h1706 := hg 1706 (.mul 764 938) (by decide +kernel)
  have h1701 := hg 1701 (.add 1651 1700) (by decide +kernel)
  have h1700 := hg 1700 (.mul 762 938) (by decide +kernel)
  have h1651 := hg 1651 (.add 1613 1650) (by decide +kernel)
  have h1650 := hg 1650 (.mul 896 936) (by decide +kernel)
  have h1613 := hg 1613 (.add 1561 1612) (by decide +kernel)
  have h1612 := hg 1612 (.mul 764 934) (by decide +kernel)
  have h1561 := hg 1561 (.add 955 1560) (by decide +kernel)
  have h1560 := hg 1560 (.mul 765 956) (by decide +kernel)
  simp only [graphOpReal] at h2038 h2011 h2010 h1973 h1972 h1970 h1965 h1964 h1921 h1920 h1885 h1884 h1882 h1877 h1876 h1831 h1830 h1797 h1796 h1794 h1789 h1788 h1741 h1740 h1709 h1708 h1706 h1701 h1700 h1651 h1650 h1613 h1612 h1561 h1560
  simp only [h2038,h2011,h2010,h1973,h1972,h1970,h1965,h1964,h1921,h1920,h1885,h1884,h1882,h1877,h1876,h1831,h1830,h1797,h1796,h1794,h1789,h1788,h1741,h1740,h1709,h1708,h1706,h1701,h1700,h1651,h1650,h1613,h1612,h1561,h1560]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow31 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[31]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (31:ℕ) := by
  change v 2039 = _
  have h2039 := hg 2039 (.add 975 2013) (by decide +kernel)
  have h2013 := hg 2013 (.add 1969 2012) (by decide +kernel)
  have h2012 := hg 2012 (.mul 305 977) (by decide +kernel)
  have h1969 := hg 1969 (.add 1923 1968) (by decide +kernel)
  have h1968 := hg 1968 (.mul 304 978) (by decide +kernel)
  have h1923 := hg 1923 (.add 1881 1922) (by decide +kernel)
  have h1922 := hg 1922 (.mul 888 945) (by decide +kernel)
  have h1881 := hg 1881 (.add 1833 1880) (by decide +kernel)
  have h1880 := hg 1880 (.mul 302 979) (by decide +kernel)
  have h1833 := hg 1833 (.add 1793 1832) (by decide +kernel)
  have h1832 := hg 1832 (.mul 892 944) (by decide +kernel)
  have h1793 := hg 1793 (.add 1743 1792) (by decide +kernel)
  have h1792 := hg 1792 (.mul 894 942) (by decide +kernel)
  have h1743 := hg 1743 (.add 1705 1742) (by decide +kernel)
  have h1742 := hg 1742 (.mul 762 940) (by decide +kernel)
  have h1705 := hg 1705 (.add 1653 1704) (by decide +kernel)
  have h1704 := hg 1704 (.mul 896 938) (by decide +kernel)
  have h1653 := hg 1653 (.add 1617 1652) (by decide +kernel)
  have h1652 := hg 1652 (.mul 764 936) (by decide +kernel)
  have h1617 := hg 1617 (.add 930 1616) (by decide +kernel)
  have h1616 := hg 1616 (.mul 765 934) (by decide +kernel)
  simp only [graphOpReal] at h2039 h2013 h2012 h1969 h1968 h1923 h1922 h1881 h1880 h1833 h1832 h1793 h1792 h1743 h1742 h1705 h1704 h1653 h1652 h1617 h1616
  simp only [h2039,h2013,h2012,h1969,h1968,h1923,h1922,h1881,h1880,h1833,h1832,h1793,h1792,h1743,h1742,h1705,h1704,h1653,h1652,h1617,h1616]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow32 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[32]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (32:ℕ) := by
  change v 2040 = _
  have h2040 := hg 2040 (.add 976 2015) (by decide +kernel)
  have h2015 := hg 2015 (.add 1979 2014) (by decide +kernel)
  have h2014 := hg 2014 (.mul 305 978) (by decide +kernel)
  have h1979 := hg 1979 (.add 1971 1978) (by decide +kernel)
  have h1978 := hg 1978 (.mul 37 1976) (by decide +kernel)
  have h1976 := hg 1976 (.mul 304 892) (by decide +kernel)
  have h1971 := hg 1971 (.add 1925 1970) (by decide +kernel)
  have h1970 := hg 1970 (.mul 304 888) (by decide +kernel)
  have h1925 := hg 1925 (.add 1891 1924) (by decide +kernel)
  have h1924 := hg 1924 (.mul 945 979) (by decide +kernel)
  have h1891 := hg 1891 (.add 1883 1890) (by decide +kernel)
  have h1890 := hg 1890 (.mul 37 1888) (by decide +kernel)
  have h1888 := hg 1888 (.mul 302 762) (by decide +kernel)
  have h1883 := hg 1883 (.add 1835 1882) (by decide +kernel)
  have h1882 := hg 1882 (.mul 302 892) (by decide +kernel)
  have h1835 := hg 1835 (.add 1803 1834) (by decide +kernel)
  have h1834 := hg 1834 (.mul 894 944) (by decide +kernel)
  have h1803 := hg 1803 (.add 1795 1802) (by decide +kernel)
  have h1802 := hg 1802 (.mul 37 1800) (by decide +kernel)
  have h1800 := hg 1800 (.mul 764 942) (by decide +kernel)
  have h1795 := hg 1795 (.add 1745 1794) (by decide +kernel)
  have h1794 := hg 1794 (.mul 762 942) (by decide +kernel)
  have h1745 := hg 1745 (.add 1707 1744) (by decide +kernel)
  have h1744 := hg 1744 (.mul 896 940) (by decide +kernel)
  have h1707 := hg 1707 (.add 1655 1706) (by decide +kernel)
  have h1706 := hg 1706 (.mul 764 938) (by decide +kernel)
  have h1655 := hg 1655 (.add 956 1654) (by decide +kernel)
  have h1654 := hg 1654 (.mul 765 936) (by decide +kernel)
  simp only [graphOpReal] at h2040 h2015 h2014 h1979 h1978 h1976 h1971 h1970 h1925 h1924 h1891 h1890 h1888 h1883 h1882 h1835 h1834 h1803 h1802 h1800 h1795 h1794 h1745 h1744 h1707 h1706 h1655 h1654
  simp only [h2040,h2015,h2014,h1979,h1978,h1976,h1971,h1970,h1925,h1924,h1891,h1890,h1888,h1883,h1882,h1835,h1834,h1803,h1802,h1800,h1795,h1794,h1745,h1744,h1707,h1706,h1655,h1654]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

theorem sevenCubeFGRow33 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitFG[33]! v = convCoeff 1 (v 37) (sevenLiteralVec (n:=25) sevenCubeLitF v) (sevenLiteralVec (n:=21) sevenCubeLitG v) (33:ℕ) := by
  change v 2041 = _
  have h2041 := hg 2041 (.add 977 2017) (by decide +kernel)
  have h2017 := hg 2017 (.add 1975 2016) (by decide +kernel)
  have h2016 := hg 2016 (.mul 305 888) (by decide +kernel)
  have h1975 := hg 1975 (.add 1927 1974) (by decide +kernel)
  have h1974 := hg 1974 (.mul 304 979) (by decide +kernel)
  have h1927 := hg 1927 (.add 1887 1926) (by decide +kernel)
  have h1926 := hg 1926 (.mul 892 945) (by decide +kernel)
  have h1887 := hg 1887 (.add 1837 1886) (by decide +kernel)
  have h1886 := hg 1886 (.mul 302 894) (by decide +kernel)
  have h1837 := hg 1837 (.add 1799 1836) (by decide +kernel)
  have h1836 := hg 1836 (.mul 762 944) (by decide +kernel)
  have h1799 := hg 1799 (.add 1747 1798) (by decide +kernel)
  have h1798 := hg 1798 (.mul 896 942) (by decide +kernel)
  have h1747 := hg 1747 (.add 1711 1746) (by decide +kernel)
  have h1746 := hg 1746 (.mul 764 940) (by decide +kernel)
  have h1711 := hg 1711 (.add 934 1710) (by decide +kernel)
  have h1710 := hg 1710 (.mul 765 938) (by decide +kernel)
  simp only [graphOpReal] at h2041 h2017 h2016 h1975 h1974 h1927 h1926 h1887 h1886 h1837 h1836 h1799 h1798 h1747 h1746 h1711 h1710
  simp only [h2041,h2017,h2016,h1975,h1974,h1927,h1926,h1887,h1886,h1837,h1836,h1799,h1798,h1747,h1746,h1711,h1710]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitF,sevenCubeLitG,convCoeff,slotPairCoeff,Fin.sum_univ_succ]

end
end ChapterSixVolume
end

-- SevenDirectCubeYVec.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

theorem sevenCubeYRow00 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[0]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (0:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (0:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (0:ℕ) := by
  change v 1004 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow01 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[1]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (1:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (1:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (1:ℕ) := by
  change v 1000 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow02 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[2]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (2:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (2:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (2:ℕ) := by
  change v 1097 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow03 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[3]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (3:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (3:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (3:ℕ) := by
  change v 2065 = _
  have h2065 := hg 2065 (.add 2052 2064) (by decide +kernel)
  have h2064 := hg 2064 (.mul 36 88) (by decide +kernel)
  have h2052 := hg 2052 (.add 1093 2051) (by decide +kernel)
  have h2051 := hg 2051 (.mul 3 35) (by decide +kernel)
  simp only [graphOpReal] at h2065 h2064 h2052 h2051
  simp only [h2065,h2064,h2052,h2051]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow04 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[4]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (4:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (4:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (4:ℕ) := by
  change v 1191 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow05 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[5]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (5:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (5:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (5:ℕ) := by
  change v 2067 = _
  have h2067 := hg 2067 (.add 2054 2066) (by decide +kernel)
  have h2066 := hg 2066 (.mul 4 36) (by decide +kernel)
  have h2054 := hg 2054 (.add 1187 2053) (by decide +kernel)
  have h2053 := hg 2053 (.mul 2 35) (by decide +kernel)
  simp only [graphOpReal] at h2067 h2066 h2054 h2053
  simp only [h2067,h2066,h2054,h2053]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow06 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[6]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (6:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (6:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (6:ℕ) := by
  change v 2069 = _
  have h2069 := hg 2069 (.add 2056 2068) (by decide +kernel)
  have h2068 := hg 2068 (.mul 0 36) (by decide +kernel)
  have h2056 := hg 2056 (.add 1285 2055) (by decide +kernel)
  have h2055 := hg 2055 (.mul 1 35) (by decide +kernel)
  simp only [graphOpReal] at h2069 h2068 h2056 h2055
  simp only [h2069,h2068,h2056,h2055]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow07 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[7]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (7:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (7:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (7:ℕ) := by
  change v 2058 = _
  have h2058 := hg 2058 (.add 1281 2057) (by decide +kernel)
  have h2057 := hg 2057 (.mul 35 92) (by decide +kernel)
  simp only [graphOpReal] at h2058 h2057
  simp only [h2058,h2057]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow08 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[8]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (8:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (8:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (8:ℕ) := by
  change v 2070 = _
  have h2070 := hg 2070 (.add 36 1379) (by decide +kernel)
  simp only [graphOpReal] at h2070
  simp only [h2070]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow09 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[9]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (9:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (9:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (9:ℕ) := by
  change v 2060 = _
  have h2060 := hg 2060 (.add 1375 2059) (by decide +kernel)
  have h2059 := hg 2059 (.mul 35 93) (by decide +kernel)
  simp only [graphOpReal] at h2060 h2059
  simp only [h2060,h2059]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow10 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[10]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (10:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (10:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (10:ℕ) := by
  change v 2062 = _
  have h2062 := hg 2062 (.add 1473 2061) (by decide +kernel)
  have h2061 := hg 2061 (.mul 35 94) (by decide +kernel)
  simp only [graphOpReal] at h2062 h2061
  simp only [h2062,h2061]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow11 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[11]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (11:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (11:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (11:ℕ) := by
  change v 1469 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow12 (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[12]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (12:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (12:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (12:ℕ) := by
  change v 2063 = _
  have h2063 := hg 2063 (.add 35 1567) (by decide +kernel)
  simp only [graphOpReal] at h2063
  simp only [h2063]
  seven_norm_then_ring norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow13 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[13]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (13:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (13:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (13:ℕ) := by
  change v 1563 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow14 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[14]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (14:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (14:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (14:ℕ) := by
  change v 1661 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow15 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[15]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (15:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (15:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (15:ℕ) := by
  change v 1657 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow16 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[16]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (16:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (16:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (16:ℕ) := by
  change v 1755 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow17 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[17]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (17:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (17:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (17:ℕ) := by
  change v 1751 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow18 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[18]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (18:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (18:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (18:ℕ) := by
  change v 1849 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow19 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[19]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (19:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (19:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (19:ℕ) := by
  change v 1845 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow20 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[20]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (20:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (20:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (20:ℕ) := by
  change v 1943 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow21 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[21]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (21:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (21:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (21:ℕ) := by
  change v 1939 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow22 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[22]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (22:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (22:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (22:ℕ) := by
  change v 1995 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow23 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[23]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (23:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (23:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (23:ℕ) := by
  change v 1997 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow24 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[24]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (24:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (24:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (24:ℕ) := by
  change v 2032 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow25 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[25]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (25:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (25:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (25:ℕ) := by
  change v 2033 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow26 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[26]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (26:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (26:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (26:ℕ) := by
  change v 2034 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow27 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[27]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (27:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (27:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (27:ℕ) := by
  change v 2035 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow28 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[28]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (28:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (28:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (28:ℕ) := by
  change v 2036 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow29 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[29]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (29:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (29:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (29:ℕ) := by
  change v 2037 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow30 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[30]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (30:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (30:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (30:ℕ) := by
  change v 2038 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow31 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[31]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (31:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (31:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (31:ℕ) := by
  change v 2039 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow32 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[32]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (32:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (32:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (32:ℕ) := by
  change v 2040 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow33 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[33]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (33:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (33:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (33:ℕ) := by
  change v 2041 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow34 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[34]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (34:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (34:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (34:ℕ) := by
  change v 2042 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow35 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[35]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (35:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (35:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (35:ℕ) := by
  change v 2043 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow36 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[36]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (36:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (36:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (36:ℕ) := by
  change v 2044 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow37 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[37]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (37:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (37:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (37:ℕ) := by
  change v 2045 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow38 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[38]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (38:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (38:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (38:ℕ) := by
  change v 2046 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow39 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[39]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (39:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (39:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (39:ℕ) := by
  change v 2047 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow40 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[40]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (40:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (40:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (40:ℕ) := by
  change v 2048 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow41 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[41]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (41:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (41:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (41:ℕ) := by
  change v 2049 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow42 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[42]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (42:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (42:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (42:ℕ) := by
  change v 2050 = _
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad]

theorem sevenCubeYRow43 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[43]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (43:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (43:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (43:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad,sevenCubeLitY,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeYRow44 (x v : ℕ → ℝ) (_hg : GraphRealizes sevenCubeOps x v) :
    sevenRawValue sevenCubeLitY[44]! v = (sevenLiteralVec (n:=45) sevenCubeLitFG v) (44:Fin 45) + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) (44:ℕ) + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) (44:ℕ) := by
  norm_num [sevenLiteralVec,sevenRawValue,RawOnly.rat,RawSymbol.eval,sevenCubeLitFG,sevenCubeLitT,sevenCubeLitH,zeroPad,sevenCubeLitY,sevenRawValue,RawOnly.rat,RawSymbol.eval]

theorem sevenCubeYActualVec (x v : ℕ → ℝ) (hg : GraphRealizes sevenCubeOps x v) :
    sevenLiteralVec (n:=45) sevenCubeLitY v =
      (fun i : Fin 45 => (sevenLiteralVec (n:=45) sevenCubeLitFG v) i + v 35 * zeroPad (sevenLiteralVec (n:=13) sevenCubeLitT v) i.val + v 36 * zeroPad (sevenLiteralVec (n:=9) sevenCubeLitH v) i.val) := by
  funext i
  fin_cases i
  · exact sevenCubeYRow00 x v hg
  · exact sevenCubeYRow01 x v hg
  · exact sevenCubeYRow02 x v hg
  · exact sevenCubeYRow03 x v hg
  · exact sevenCubeYRow04 x v hg
  · exact sevenCubeYRow05 x v hg
  · exact sevenCubeYRow06 x v hg
  · exact sevenCubeYRow07 x v hg
  · exact sevenCubeYRow08 x v hg
  · exact sevenCubeYRow09 x v hg
  · exact sevenCubeYRow10 x v hg
  · exact sevenCubeYRow11 x v hg
  · exact sevenCubeYRow12 x v hg
  · exact sevenCubeYRow13 x v hg
  · exact sevenCubeYRow14 x v hg
  · exact sevenCubeYRow15 x v hg
  · exact sevenCubeYRow16 x v hg
  · exact sevenCubeYRow17 x v hg
  · exact sevenCubeYRow18 x v hg
  · exact sevenCubeYRow19 x v hg
  · exact sevenCubeYRow20 x v hg
  · exact sevenCubeYRow21 x v hg
  · exact sevenCubeYRow22 x v hg
  · exact sevenCubeYRow23 x v hg
  · exact sevenCubeYRow24 x v hg
  · exact sevenCubeYRow25 x v hg
  · exact sevenCubeYRow26 x v hg
  · exact sevenCubeYRow27 x v hg
  · exact sevenCubeYRow28 x v hg
  · exact sevenCubeYRow29 x v hg
  · exact sevenCubeYRow30 x v hg
  · exact sevenCubeYRow31 x v hg
  · exact sevenCubeYRow32 x v hg
  · exact sevenCubeYRow33 x v hg
  · exact sevenCubeYRow34 x v hg
  · exact sevenCubeYRow35 x v hg
  · exact sevenCubeYRow36 x v hg
  · exact sevenCubeYRow37 x v hg
  · exact sevenCubeYRow38 x v hg
  · exact sevenCubeYRow39 x v hg
  · exact sevenCubeYRow40 x v hg
  · exact sevenCubeYRow41 x v hg
  · exact sevenCubeYRow42 x v hg
  · exact sevenCubeYRow43 x v hg
  · exact sevenCubeYRow44 x v hg

#print axioms sevenCubeYActualVec
end
end ChapterSixVolume
end
