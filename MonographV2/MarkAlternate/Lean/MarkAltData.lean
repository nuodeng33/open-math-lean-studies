import MarkAltModel

namespace MF25.MarkAlt
open Matrix
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
set_option linter.style.longLine false


/-! The finite-field data for both examples. False selects the first (rational)
example, and true the second. The seven residues of the latter need not be in
the same order as the real roots. All pair indices are zero based. -/
local infixl:65 " +++ " => plus
local infixl:65 " ⊟ " => minus
local infixl:70 " *** " => prod
local infixr:72 " **: " => times

def p (t : K) : K := t*t + 4*1652769*(1+t)
def a (t : K) : K := t*(t+2)
def c (alt : Bool) (t : K) : K :=
  -55*1779022*p t - if alt then (231458+11285*t)*394761 else 0
def e (alt : Bool) (t : K) : K :=
  -73*1779022*p t + if alt then (2335+251471*t)*394761 else 0
def delta (alt : Bool) (t : K) := 4*688654*a t*a t - p t*e alt t
def test (alt : Bool) (t : K) :=
  (delta alt t + p t*c alt t)^2 - a t*a t*delta alt t

theorem unit_checks :
    2 * half = 1 ∧ 4 * quart = 1 ∧ (3:K) * 688654 = 1 ∧ (5:K) * 1652769 = 1 ∧
    (6:K) * 344327 = 1 ∧ (36:K) * 1779022 = 1 ∧ (10:K)^14 * 394761 = 1 := by
  decide +kernel

/-- Interpolate the six quotient rows from the two values t=0,1.
Here (2,2,3/2) are the actual prefix invariants of H and L. -/
def model (alt : Bool) (t : K) : Row :=
  let x := 3+t
  let y := 2+11*344327*t
  let z := t
  let w := 3+t
  let U := part x y z w
  let h := 3*half
  let m := (x*x-p t) **: (H *** H) +++
      (2*x*z-2*a t) **: (H *** x2) +++
      (2*x*w-2*a t) **: (H *** x1) +++
      (2*y*z-2*y*y-2*c alt t) **: (L *** x2) +++
      (2*y*w-2*y*y-2*c alt t) **: (L *** x1) +++
      (2*z*w-h*y*y-h*e alt t) **: (x1 *** x2)
  top *** top +++ top *** U +++ quart **: m

def coeffF (alt : Bool) : Row :=
  model alt 0 +++ readout 1 (-1) 4 (-2) 0 (-2)

def coeffG (alt : Bool) : Row :=
  model alt 1 ⊟ model alt 0 +++ readout (-3) 0 4 (-2) 0 (-3)

def F (alt : Bool) : Row :=
  if alt then [2065959, 4, 1584061, 1040409, 1687945, 1826165, 1181807, 1242614, 1450798, 4251, 1761618, 1347346, 1244336, 829268, 313001, 1705, 1963685, 896, 242, 211, 83, 16, 16, 0, 1] else [2065959, 4, 183709, 1727515, 287593, 1125989, 481631, 1242614, 1450798, 4251, 1761618, 1347346, 1244336, 829268, 313001, 1705, 1963685, 896, 242, 211, 83, 16, 16, 0, 1]

def G (alt : Bool) : Row :=
  if alt then [2065958, 8, 1193949, 1026948, 1125290, 1458133, 167571, 1240170, 414406, 1722357, 1757256, 310408, 1240078, 1515513, 1515141, 155, 1101901, 14, 14, 0, 1] else [2065958, 8, 527980, 522273, 459321, 92168, 867567, 1240170, 414406, 1722357, 1757256, 310408, 1240078, 1515513, 1515141, 155, 1101901, 14, 14, 0, 1]

def target (alt : Bool) : Row :=
  if alt then [7, 2065940, 1123781, 910369, 902138, 647244, 1593840, 1892145, 1137901, 1706691, 1386659, 970991, 1586949, 462690, 792093, 707555, 447826, 888664, 45186, 757636, 1615812, 1034541, 1203258, 751670, 1389274, 962010, 961175, 612978, 1012502, 652459, 448942, 830848, 345482, 206077, 1272072, 361789, 1152847, 559772, 553536, 814, 1102208, 30, 30, 0, 1] else [7, 2065940, 458892, 453436, 1606750, 2043048, 1055137, 800152, 1287482, 541474, 360689, 1763505, 1354506, 562518, 703169, 240964, 206003, 386018, 1252773, 385512, 481826, 988687, 1151395, 699345, 1891283, 1393864, 392222, 1848565, 1216664, 1352455, 1148938, 830848, 345482, 206077, 1272072, 361789, 1152847, 559772, 553536, 814, 1102208, 30, 30, 0, 1]

def root (alt : Bool) : Fin 7 → K :=
  if alt then ![183349, 723401, 857834, 1461019, 1533943, 1634830, 2031901] else ![2065955, 413191, 2065960, 826384, 295137, 1239577, 1377308]

def atMark (alt : Bool) : Fin 7 → Arm :=
  if alt then ![![183352, 2057776, 183349, 183352, 1751050, 473874, 812159, 812159, 54040, 1273366, 1768764, 976796, 1099648, 1515912],
    ![723404, 1670564, 723401, 723404, 424646, 1357367, 1757960, 1757960, 371230, 2027857, 1666062, 397521, 541543, 1961717],
    ![857837, 884044, 857834, 857837, 1077312, 1068381, 1541357, 1541357, 953723, 1227812, 1646353, 585685, 724683, 1558418],
    ![1461022, 268249, 1461019, 1461022, 1990445, 803813, 1063052, 1063052, 32235, 923393, 1316783, 1401543, 1229096, 1814824],
    ![1533946, 401943, 1533943, 1533946, 1111404, 2694, 1540053, 1540053, 2041438, 783544, 1156188, 92035, 627113, 1596052],
    ![1634833, 1619883, 1634830, 1634833, 1149048, 1499316, 1323365, 1323365, 1940625, 1036319, 1667382, 1719126, 1466682, 1293391],
    ![2031904, 1314866, 2031901, 2031904, 1465424, 437621, 203544, 203544, 27730, 952657, 1105059, 1781652, 1970622, 102178]] else ![![2065958, 2065952, 2065955, 2065958, 32, 1377309, 516491, 516491, 344359, 286940, 344326, 1090358, 229505, 16],
    ![413194, 413192, 413191, 413194, 1074301, 688652, 1549470, 1549470, 1556361, 1994800, 1583913, 456793, 422350, 826386],
    ![2, 344327, 2065960, 2, 1, 344325, 2065960, 2065960, 860820, 1721634, 10, 860803, 1377284, 1],
    ![826387, 137732, 826384, 826387, 1570131, 344325, 2065960, 2065960, 757519, 819497, 909027, 874585, 1515034, 1652768],
    ![295140, 1574067, 295137, 295140, 210813, 688652, 1549470, 1549470, 1229738, 352524, 1721636, 631264, 1639654, 1180548],
    ![1239580, 1928233, 1239577, 1239580, 1074301, 1377309, 516491, 516491, 2024638, 277755, 564690, 493545, 1478337, 413189],
    ![1377311, 1836413, 1377308, 1377311, 229553, 1721636, 1, 1, 803424, 363454, 229545, 1587740, 841718, 2065957]]

def reciprocal (alt : Bool) : Fin 21 → K :=
  if alt then ![1762688, 1390317, 1211210, 1463316, 1711327, 762844, 2001016, 415420, 1509827, 1644794, 81879, 731715, 418583, 1818297, 1740962, 1380452, 2056452, 429711, 1823809, 159694, 1904054] else ![946899, 1652769, 1106765, 1704418, 193684, 1756067, 5, 1549472, 1355788, 774736, 1254334, 1377309, 1239578, 295138, 826385, 516499, 1549472, 1162104, 430410, 1962664, 516494]

def fst : Fin 21 → Fin 7 := ![0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 2, 3, 3, 3, 4, 4, 5]
def snd : Fin 21 → Fin 7 := ![1, 2, 3, 4, 5, 6, 2, 3, 4, 5, 6, 3, 4, 5, 6, 4, 5, 6, 5, 6, 6]

/-- Columns 0..7 are d,e,a_H,b_H,f,c_H,j,k. Columns 8..21 and
22..35 vary the two arms separately, 36 varies beta, 37..42 the output. -/
def physical (alt : Bool) (s : Fin 21) : Mat 43 43 :=
  jacobian (F alt) (G alt) (atMark alt (fst s)) (atMark alt (snd s))
    (root alt (fst s)) (reciprocal alt s)

theorem pair_order :
    (∀ i j : Fin 7, i<j ↔ ∃ s, fst s=i ∧ snd s=j) ∧
    (∀ i j : Fin 21, fst i = fst j → snd i = snd j → i = j) := by
  decide +kernel

theorem original_roots :
    (let x := root false
     x 0 = -6 ∧ 5*x 1 = -6 ∧ x 2 = -1 ∧ 5*x 3 = -2 ∧ 7*x 4 = -2 ∧
       5*x 5 = 2 ∧ 3*x 6 = 2) ∧
    (∀ alt i j, root alt i = root alt j → i = j) := by
  decide +kernel

theorem coordinates : ∀ alt,
    coeffF alt = F alt ∧ coeffG alt = G alt ++ [0,0,0,0] ∧
    (F alt *** G alt +++ readout (-3) 1 3 4 (-3) 1) = target alt ∧
    (target alt).length = 45 ∧ (target alt).getD 44 0 = 1 ∧ (target alt).getD 43 0 = 0 := by
  decide +kernel

theorem reconstructed : ∀ alt i,
    let t := root alt i
    let b := atMark alt i
    test alt t = 0 ∧ p t ≠ 0 ∧ a t ≠ 0 ∧
    b 0 = 3+t ∧ b 1 = 2+11*344327*t ∧ b 2 = t ∧ b 3 = 3+t ∧
    b 4 = p t ∧ b 5 * (p t*a t) = delta alt t + p t*c alt t ∧
    b 6 * p t = a t ∧ b 7 * p t = a t ∧
    value b = (F alt +++ t **: G alt) := by
  decide +kernel

theorem denominators : ∀ alt s,
    let h := atMark alt (snd s) 0 - atMark alt (fst s) 0
    h ≠ 0 ∧ h = root alt (snd s) - root alt (fst s) ∧ h * reciprocal alt s = 1 := by
  decide +kernel

#print axioms unit_checks
#print axioms pair_order
#print axioms original_roots
#print axioms coordinates
#print axioms reconstructed
#print axioms denominators

end MF25.MarkAlt
