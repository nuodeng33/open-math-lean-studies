module

public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-! Exact 11-row ordered B polar prefix Euclidean division certificate and
derivation of the 9 balanced constant-pole corner equations `cornerV0..cornerV8`
matching `Monograph/ABC/ReviewB/check_balanced_pole.py` (`universal` + `corner`). -/
@[expose] public section
set_option maxHeartbeats 1600000
set_option maxRecDepth 64000
set_option linter.unusedVariables false
namespace MultiplicationBudget.BReflection

def cornerNum0 {F : Type*} [CommRing F] (B d f g t x u : F) : F :=
  ((-((330 : F) * B ^ 2) + (180 : F) * B * d ^ 2 + -((1620 : F) * B * d) + (30 : F) * B * f + -(B * g ^ 2) + (510 : F) * B + (120 : F) * d ^ 3 + -((6 : F) * d ^ 2 * f)) +
  (-((300 : F) * d ^ 2) + (18 : F) * d * f + -((36 : F) * d) + f ^ 2 + -((6 : F) * f * t) + (4 : F) * f + (10 : F)))

noncomputable def cornerV0 {F : Type*} [Field F] (B d f g t x u : F) : F :=
  cornerNum0 B d f g t x u / (3 : F)

lemma cornerNum0_eq_zero_of_cornerV0 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h : cornerV0 B d f g t x u = 0) :
    cornerNum0 B d f g t x u = 0 := by
  unfold cornerV0 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)

def cornerNum1 {F : Type*} [CommRing F] (B d f g t x u : F) : F :=
  ((-((66 : F) * B ^ 2) + -((1560 : F) * B * d) + (40 : F) * B * f + (30 : F) * B * g + (2840 : F) * B + (120 : F) * d ^ 3 + -((6 : F) * d ^ 2 * g) + -((2340 : F) * d ^ 2)) +
  ((240 : F) * d * f + (18 : F) * d * g + (2220 : F) * d + -((5 : F) * f ^ 2) + -((200 : F) * f) + -((6 : F) * g * t) + (4 : F) * g + (214 : F)))

noncomputable def cornerV1 {F : Type*} [Field F] (B d f g t x u : F) : F :=
  cornerNum1 B d f g t x u / (3 : F)

lemma cornerNum1_eq_zero_of_cornerV1 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h : cornerV1 B d f g t x u = 0) :
    cornerNum1 B d f g t x u = 0 := by
  unfold cornerV1 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)

def cornerNum2 {F : Type*} [CommRing F] (B d f g t x u : F) : F :=
  ((((1116 : F) * B ^ 2 + -((1140 : F) * B * d ^ 2) + (120 : F) * B * d * g + (11280 : F) * B * d + -((350 : F) * B * f) + -((3 : F) * B * g ^ 2) + -((450 : F) * B * g) + (120 : F) * B * t) +
  (-((7750 : F) * B) + -((1800 : F) * d ^ 3) + (102 : F) * d ^ 2 * f + (102 : F) * d ^ 2 * g + (8640 : F) * d ^ 2 + -((6 : F) * d * f * g) + -((1026 : F) * d * f) + -((146 : F) * d * g))) +
  (((720 : F) * d * t + -((3564 : F) * d) + (28 : F) * f ^ 2 + (12 : F) * f * g + -((18 : F) * f * t) + (352 : F) * f + -((18 : F) * g * t) + -((600 : F) * t)) +
  (-((320 : F)))))

noncomputable def cornerV2 {F : Type*} [Field F] (B d f g t x u : F) : F :=
  cornerNum2 B d f g t x u / (3 : F)

lemma cornerNum2_eq_zero_of_cornerV2 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h : cornerV2 B d f g t x u = 0) :
    cornerNum2 B d f g t x u = 0 := by
  unfold cornerV2 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)

def cornerNum3 {F : Type*} [CommRing F] (B d f g t x u : F) : F :=
  -((120 : F) * B * d) + (540 : F) * B + -((360 : F) * d ^ 2) + (600 : F) * d + (2 : F) * f * g + (36 : F)

noncomputable def cornerV3 {F : Type*} [Field F] (B d f g t x u : F) : F :=
  cornerNum3 B d f g t x u / (3 : F)

lemma cornerNum3_eq_zero_of_cornerV3 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h : cornerV3 B d f g t x u = 0) :
    cornerNum3 B d f g t x u = 0 := by
  unfold cornerV3 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)

def cornerNum4 {F : Type*} [CommRing F] (B d f g t x u : F) : F :=
  ((((108 : F) * B ^ 3 + (20736 : F) * B ^ 2 * d + -((198 : F) * B ^ 2 * f) + -((990 : F) * B ^ 2 * g) + -((65196 : F) * B ^ 2) + -((5400 : F) * B * d ^ 3) + (540 : F) * B * d ^ 2 * g + (97740 : F) * B * d ^ 2) +
  ((-((5040 : F) * B * d * f) + -((4860 : F) * B * d * g) + (1080 : F) * B * d * t + -((174780 : F) * B * d) + (60 : F) * B * f ^ 2 + (90 : F) * B * f * g + (10140 : F) * B * f + -(B * g ^ 3)) +
  ((1530 : F) * B * g + -((4860 : F) * B * t) + (600 : F) * B + -((6480 : F) * d ^ 4) + (360 : F) * d ^ 3 * f + (360 : F) * d ^ 3 * g + (54720 : F) * d ^ 3 + -((18 : F) * d ^ 2 * f * g)))) +
  ((-((8100 : F) * d ^ 2 * f) + -((900 : F) * d ^ 2 * g) + (3240 : F) * d ^ 2 * t + -((53460 : F) * d ^ 2) + (360 : F) * d * f ^ 2 + (54 : F) * d * f * g + (8460 : F) * d * f + -((108 : F) * d * g)) +
  ((-((5400 : F) * d * t) + -((9900 : F) * d) + -((5 : F) * f ^ 3) + (3 : F) * f ^ 2 * g + -((300 : F) * f ^ 2) + -((18 : F) * f * g * t) + (12 : F) * f * g + (750 : F) * f) +
  ((30 : F) * g + -((324 : F) * t) + -((1080 : F) * x) + (1580 : F)))))

noncomputable def cornerV4 {F : Type*} [Field F] (B d f g t x u : F) : F :=
  cornerNum4 B d f g t x u / (27 : F)

lemma cornerNum4_eq_zero_of_cornerV4 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h : cornerV4 B d f g t x u = 0) :
    cornerNum4 B d f g t x u = 0 := by
  unfold cornerV4 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)

def cornerNum5 {F : Type*} [CommRing F] (B d f g t x u : F) : F :=
  (((((52488 : F) * B ^ 3 * d + -((3996 : F) * B ^ 3 * g) + -((430920 : F) * B ^ 3) + (933120 : F) * B ^ 2 * d ^ 2 + -((23976 : F) * B ^ 2 * d * f) + -((71280 : F) * B ^ 2 * d * g) + -((4805892 : F) * B ^ 2 * d) + (1620 : F) * B ^ 2 * f * g) +
  (((134784 : F) * B ^ 2 * f + (540 : F) * B ^ 2 * g ^ 2 + (108540 : F) * B ^ 2 * g + -((23328 : F) * B ^ 2 * t) + (3321324 : F) * B ^ 2 + -((76140 : F) * B * d ^ 4) + (5400 : F) * B * d ^ 3 * g + (2533680 : F) * B * d ^ 3) +
  (-((187920 : F) * B * d ^ 2 * f) + (324 : F) * B * d ^ 2 * g ^ 2 + -((192780 : F) * B * d ^ 2 * g) + (9720 : F) * B * d ^ 2 * t + -((8006040 : F) * B * d ^ 2) + (3240 : F) * B * d * f ^ 2 + (12150 : F) * B * d * f * g + (798660 : F) * B * d * f))) +
  ((-((24 : F) * B * d * g ^ 3) + (4428 : F) * B * d * g ^ 2 + (3240 : F) * B * d * g * t + (283500 : F) * B * d * g + -((165240 : F) * B * d * t) + (4139100 : F) * B * d + -((180 : F) * B * f ^ 2 * g) + -((12150 : F) * B * f ^ 2)) +
  ((-((144 : F) * B * f * g ^ 2) + -((16650 : F) * B * f * g) + -((463968 : F) * B * f) + -((84 : F) * B * g ^ 3) + -((216 : F) * B * g ^ 2 * t) + -((5526 : F) * B * g ^ 2) + -((8100 : F) * B * g * t) + -((80424 : F) * B * g)) +
  ((1620 : F) * B * t ^ 2 + (97200 : F) * B * t + -((1620 : F) * B * x) + (239760 : F) * B + -((66744 : F) * d ^ 5) + (3672 : F) * d ^ 4 * f + (3672 : F) * d ^ 4 * g + (813780 : F) * d ^ 4)))) +
  (((-((180 : F) * d ^ 3 * f * g) + -((135432 : F) * d ^ 3 * f) + -((14832 : F) * d ^ 3 * g) + (32400 : F) * d ^ 3 * t + -((1476144 : F) * d ^ 3) + (6696 : F) * d ^ 2 * f ^ 2 + (2106 : F) * d ^ 2 * f * g + (1944 : F) * d ^ 2 * f * t) +
  (((320652 : F) * d ^ 2 * f + (1944 : F) * d ^ 2 * g * t + (8100 : F) * d ^ 2 * g + -((106920 : F) * d ^ 2 * t) + (444096 : F) * d ^ 2 + -((120 : F) * d * f ^ 3) + -((90 : F) * d * f ^ 2 * g) + -((18108 : F) * d * f ^ 2)) +
  (-((432 : F) * d * f * g * t) + -((3168 : F) * d * f * g) + (7128 : F) * d * f * t + -((160848 : F) * d * f) + -((1512 : F) * d * g * t) + (2340 : F) * d * g + (9720 : F) * d * t ^ 2 + (31752 : F) * d * t))) +
  ((-((9720 : F) * d * x) + (74424 : F) * d + (4 : F) * f ^ 3 * g + (192 : F) * f ^ 3 + (222 : F) * f ^ 2 * g + (216 : F) * f ^ 2 * t + (10764 : F) * f ^ 2 + -((216 : F) * f * g * t)) +
  ((-((114 : F) * f * g) + -((648 : F) * f * t ^ 2) + -((16956 : F) * f * t) + -((3312 : F) * f) + -((648 : F) * g * t ^ 2) + (540 : F) * g * t + -((4 : F) * g) + -((8100 : F) * t ^ 2)) +
  ((11880 : F) * t + (8100 : F) * x + (2076 : F))))))

noncomputable def cornerV5 {F : Type*} [Field F] (B d f g t x u : F) : F :=
  cornerNum5 B d f g t x u / (81 : F)

lemma cornerNum5_eq_zero_of_cornerV5 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h : cornerV5 B d f g t x u = 0) :
    cornerNum5 B d f g t x u = 0 := by
  unfold cornerV5 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)

def cornerNum6 {F : Type*} [CommRing F] (B d f g t x u : F) : F :=
  (((((-((82458 : F) * B ^ 4) + (171720 : F) * B ^ 3 * d ^ 2 + -((23976 : F) * B ^ 3 * d * g) + -((2041038 : F) * B ^ 3 * d) + (40068 : F) * B ^ 3 * f + (810 : F) * B ^ 3 * g ^ 2 + (93636 : F) * B ^ 3 * g + -((11988 : F) * B ^ 3 * t)) +
  ((2512566 : F) * B ^ 3 + (1321920 : F) * B ^ 2 * d ^ 3 + -((55080 : F) * B ^ 2 * d ^ 2 * f) + -((178200 : F) * B ^ 2 * d ^ 2 * g) + -((7888590 : F) * B ^ 2 * d ^ 2) + (6480 : F) * B ^ 2 * d * f * g + (554040 : F) * B ^ 2 * d * f + (7695 : F) * B ^ 2 * d * g ^ 2)) +
  (((579960 : F) * B ^ 2 * d * g + -((194400 : F) * B ^ 2 * d * t) + (8765010 : F) * B ^ 2 * d + -((5940 : F) * B ^ 2 * f ^ 2) + -((180 : F) * B ^ 2 * f * g ^ 2) + -((22680 : F) * B ^ 2 * f * g) + (4860 : F) * B ^ 2 * f * t + -((611010 : F) * B ^ 2 * f)) +
  (-((138 : F) * B ^ 2 * g ^ 3) + -((12375 : F) * B ^ 2 * g ^ 2) + (3240 : F) * B ^ 2 * g * t + -((295488 : F) * B ^ 2 * g) + (238140 : F) * B ^ 2 * t + -((627210 : F) * B ^ 2) + -((33372 : F) * B * d ^ 5) + (3672 : F) * B * d ^ 4 * g))) +
  ((((1382670 : F) * B * d ^ 4 + -((170910 : F) * B * d ^ 3 * f) + -((90 : F) * B * d ^ 3 * g ^ 2) + -((125712 : F) * B * d ^ 3 * g) + (16200 : F) * B * d ^ 3 * t + -((4806540 : F) * B * d ^ 3) + (4320 : F) * B * d ^ 2 * f ^ 2 + (15012 : F) * B * d ^ 2 * f * g) +
  ((771390 : F) * B * d ^ 2 * f + (2025 : F) * B * d ^ 2 * g ^ 2 + (1944 : F) * B * d ^ 2 * g * t + (216972 : F) * B * d ^ 2 * g + -((520020 : F) * B * d ^ 2 * t) + (3092688 : F) * B * d ^ 2 + -((360 : F) * B * d * f ^ 2 * g) + -((31995 : F) * B * d * f ^ 2))) +
  ((-((225 : F) * B * d * f * g ^ 2) + -((28116 : F) * B * d * f * g) + (36450 : F) * B * d * f * t + -((565704 : F) * B * d * f) + -((216 : F) * B * d * g ^ 2 * t) + -((2340 : F) * B * d * g ^ 2) + (26568 : F) * B * d * g * t + -((79524 : F) * B * d * g)) +
  ((4860 : F) * B * d * t ^ 2 + (753300 : F) * B * d * t + -((4860 : F) * B * d * x) + (356886 : F) * B * d + (270 : F) * B * f ^ 3 + (6 : F) * B * f ^ 2 * g ^ 2 + (846 : F) * B * f ^ 2 * g + -((540 : F) * B * f ^ 2 * t))))) +
  (((((28485 : F) * B * f ^ 2 + (195 : F) * B * f * g ^ 2 + -((1188 : F) * B * f * g * t) + (4788 : F) * B * f * g + -((49950 : F) * B * f * t) + -((94392 : F) * B * f) + -((756 : F) * B * g ^ 2 * t) + (213 : F) * B * g ^ 2) +
  (-((648 : F) * B * g * t ^ 2) + -((33156 : F) * B * g * t) + (12024 : F) * B * g + -((12150 : F) * B * t ^ 2) + -((247104 : F) * B * t) + (2430 : F) * B * x + (161784 : F) * B + -((4212 : F) * d ^ 6))) +
  (((324 : F) * d ^ 5 * f + (116964 : F) * d ^ 5 + -((26406 : F) * d ^ 4 * f) + (11016 : F) * d ^ 4 * t + -((316062 : F) * d ^ 4) + (1944 : F) * d ^ 3 * f ^ 2 + -((540 : F) * d ^ 3 * f * t) + (85266 : F) * d ^ 3 * f) +
  (-((44496 : F) * d ^ 3 * t) + (226584 : F) * d ^ 3 + -((48 : F) * d ^ 2 * f ^ 3) + -((7497 : F) * d ^ 2 * f ^ 2) + (6318 : F) * d ^ 2 * f * t + -((77202 : F) * d ^ 2 * f) + (2916 : F) * d ^ 2 * t ^ 2 + (24300 : F) * d ^ 2 * t))) +
  (((-((4860 : F) * d ^ 2 * x) + (40764 : F) * d ^ 2 + (237 : F) * d * f ^ 3 + -((270 : F) * d * f ^ 2 * t) + (8172 : F) * d * f ^ 2 + -((648 : F) * d * f * t ^ 2) + -((9504 : F) * d * f * t) + (405 : F) * d * f * x) +
  (-((5148 : F) * d * f) + -((2268 : F) * d * t ^ 2) + (7020 : F) * d * t + (8100 : F) * d * x + -((7068 : F) * d) + -((2 : F) * f ^ 4) + (12 : F) * f ^ 3 * t + -((277 : F) * f ^ 3))) +
  (((666 : F) * f ^ 2 * t + (141 : F) * f ^ 2 + -((324 : F) * f * t ^ 2) + -((342 : F) * f * t) + -((1215 : F) * f * x) + (81 : F) * f * u + (584 : F) * f + -((648 : F) * t ^ 3)) +
  ((810 : F) * t ^ 2 + -((12 : F) * t) + (486 : F) * x + (202 : F))))))

noncomputable def cornerV6 {F : Type*} [Field F] (B d f g t x u : F) : F :=
  cornerNum6 B d f g t x u / (81 : F)

lemma cornerNum6_eq_zero_of_cornerV6 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h : cornerV6 B d f g t x u = 0) :
    cornerNum6 B d f g t x u = 0 := by
  unfold cornerV6 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)

def cornerNum7 {F : Type*} [CommRing F] (B d f g t x u : F) : F :=
  ((((((6966 : F) * B ^ 4 + -((381834 : F) * B ^ 3 * d) + -((3294 : F) * B ^ 3 * f) + (36666 : F) * B ^ 3 * g + (2361366 : F) * B ^ 3 + (275724 : F) * B ^ 2 * d ^ 3 + -((53460 : F) * B ^ 2 * d ^ 2 * g) + -((5196150 : F) * B ^ 2 * d ^ 2)) +
  ((174474 : F) * B ^ 2 * d * f + (3240 : F) * B ^ 2 * d * g ^ 2 + (555930 : F) * B ^ 2 * d * g + -((68688 : F) * B ^ 2 * d * t) + (18240552 : F) * B ^ 2 * d + (630 : F) * B ^ 2 * f ^ 2 + -((13140 : F) * B ^ 2 * f * g) + -((855162 : F) * B ^ 2 * f))) +
  ((-((63 : F) * B ^ 2 * g ^ 3) + -((11610 : F) * B ^ 2 * g ^ 2) + (4860 : F) * B ^ 2 * g * t + -((643770 : F) * B ^ 2 * g) + (366444 : F) * B ^ 2 * t + -((8536932 : F) * B ^ 2) + (1054620 : F) * B * d ^ 4 + -((62640 : F) * B * d ^ 3 * f)) +
  (-((169290 : F) * B * d ^ 3 * g) + -((8175060 : F) * B * d ^ 3) + (9126 : F) * B * d ^ 2 * f * g + (960660 : F) * B * d ^ 2 * f + (7992 : F) * B * d ^ 2 * g ^ 2 + (687150 : F) * B * d ^ 2 * g + -((541080 : F) * B * d ^ 2 * t) + (15759036 : F) * B * d ^ 2))) +
  (((-((19305 : F) * B * d * f ^ 2) + -((360 : F) * B * d * f * g ^ 2) + -((69228 : F) * B * d * f * g) + (20520 : F) * B * d * f * t + -((2751300 : F) * B * d * f) + -((102 : F) * B * d * g ^ 3) + -((10116 : F) * B * d * g ^ 2) + (39690 : F) * B * d * g * t) +
  (-((250398 : F) * B * d * g) + (2160000 : F) * B * d * t + (732402 : F) * B * d + -((75 : F) * B * f ^ 3) + (999 : F) * B * f ^ 2 * g + (78615 : F) * B * f ^ 2 + (3 : F) * B * f * g ^ 3 + (648 : F) * B * f * g ^ 2)) +
  ((-((1134 : F) * B * f * g * t) + (49356 : F) * B * f * g + -((77760 : F) * B * f * t) + (737910 : F) * B * f + (18 : F) * B * g ^ 3 + -((648 : F) * B * g ^ 2 * t) + -((3240 : F) * B * g ^ 2) + -((58050 : F) * B * g * t)) +
  (-((244836 : F) * B * g) + (1620 : F) * B * t ^ 2 + -((1115856 : F) * B * t) + (17820 : F) * B * x + -((3572394 : F) * B) + -((4212 : F) * d ^ 6) + (324 : F) * d ^ 5 * g + (301644 : F) * d ^ 5)))) +
  ((((-((56160 : F) * d ^ 4 * f) + -((21654 : F) * d ^ 4 * g) + (11016 : F) * d ^ 4 * t + -((1734750 : F) * d ^ 4) + (2250 : F) * d ^ 3 * f ^ 2 + (4014 : F) * d ^ 3 * f * g + (439380 : F) * d ^ 3 * f + -((540 : F) * d ^ 3 * g * t)) +
  ((54414 : F) * d ^ 3 * g + -((364176 : F) * d ^ 3 * t) + (2472912 : F) * d ^ 3 + -((162 : F) * d ^ 2 * f ^ 2 * g) + -((28971 : F) * d ^ 2 * f ^ 2) + -((12960 : F) * d ^ 2 * f * g) + (45360 : F) * d ^ 2 * f * t + -((784296 : F) * d ^ 2 * f))) +
  (((8262 : F) * d ^ 2 * g * t + -((36126 : F) * d ^ 2 * g) + (2916 : F) * d ^ 2 * t ^ 2 + (718956 : F) * d ^ 2 * t + -((4860 : F) * d ^ 2 * x) + -((371520 : F) * d ^ 2) + (405 : F) * d * f ^ 3 + (684 : F) * d * f ^ 2 * g) +
  (-((1080 : F) * d * f ^ 2 * t) + (63558 : F) * d * f ^ 2 + -((1026 : F) * d * f * g * t) + (11106 : F) * d * f * g + -((106920 : F) * d * f * t) + (207846 : F) * d * f + -((648 : F) * d * g * t ^ 2) + -((11016 : F) * d * g * t)))) +
  ((((405 : F) * d * g * x + (1278 : F) * d * g + (20412 : F) * d * t ^ 2 + -((251964 : F) * d * t) + (30780 : F) * d * x + (55188 : F) * d + (5 : F) * f ^ 4 + -(f ^ 3 * g)) +
  (-((1271 : F) * f ^ 3) + (18 : F) * f ^ 2 * g * t + -((708 : F) * f ^ 2 * g) + (1944 : F) * f ^ 2 * t + -((16251 : F) * f ^ 2) + (1782 : F) * f * g * t + -((246 : F) * f * g) + (47304 : F) * f * t)) +
  ((-((1080 : F) * f * x) + -((3962 : F) * f) + -((972 : F) * g * t ^ 2) + (198 : F) * g * t + -((1215 : F) * g * x) + (81 : F) * g * u + -((530 : F) * g) + -((648 : F) * t ^ 3)) +
  (-((33534 : F) * t ^ 2) + (13932 : F) * t + -((19170 : F) * x) + -((27850 : F)))))))

noncomputable def cornerV7 {F : Type*} [Field F] (B d f g t x u : F) : F :=
  cornerNum7 B d f g t x u / (81 : F)

lemma cornerNum7_eq_zero_of_cornerV7 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h : cornerV7 B d f g t x u = 0) :
    cornerNum7 B d f g t x u = 0 := by
  unfold cornerV7 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)

def cornerNum8 {F : Type*} [CommRing F] (B d f g t x u : F) : F :=
  ((((((23490 : F) * B ^ 4 + -((215784 : F) * B ^ 3 * d ^ 2) + (38556 : F) * B ^ 3 * d * g + (2950992 : F) * B ^ 3 * d + -((27648 : F) * B ^ 3 * f) + -((1566 : F) * B ^ 3 * g ^ 2) + -((265248 : F) * B ^ 3 * g) + (15876 : F) * B ^ 3 * t) +
  (-((4523094 : F) * B ^ 3) + -((3402324 : F) * B ^ 2 * d ^ 3) + (104490 : F) * B ^ 2 * d ^ 2 * f + (587250 : F) * B ^ 2 * d ^ 2 * g + (16914096 : F) * B ^ 2 * d ^ 2 + -((15660 : F) * B ^ 2 * d * f * g) + -((1151766 : F) * B ^ 2 * d * f) + -((29295 : F) * B ^ 2 * d * g ^ 2))) +
  ((-((1924290 : F) * B ^ 2 * d * g) + (780192 : F) * B ^ 2 * d * t + -((10118574 : F) * B ^ 2 * d) + (7434 : F) * B ^ 2 * f ^ 2 + (540 : F) * B ^ 2 * f * g ^ 2 + (87210 : F) * B ^ 2 * f * g + -((8208 : F) * B ^ 2 * f * t) + (1752174 : F) * B ^ 2 * f) +
  (((390 : F) * B ^ 2 * g ^ 3 + (37665 : F) * B ^ 2 * g ^ 2 + -((41040 : F) * B ^ 2 * g * t) + (476226 : F) * B ^ 2 * g + -((1860300 : F) * B ^ 2 * t) + -((13965498 : F) * B ^ 2) + (249480 : F) * B * d ^ 5 + -((44064 : F) * B * d ^ 4 * g)) + (-((5803650 : F) * B * d ^ 4) + (646110 : F) * B * d ^ 3 * f + (2502 : F) * B * d ^ 3 * g ^ 2 + (840834 : F) * B * d ^ 3 * g + -((223560 : F) * B * d ^ 3 * t) + (14871060 : F) * B * d ^ 3 + -((13500 : F) * B * d ^ 2 * f ^ 2) + -((89532 : F) * B * d ^ 2 * f * g))))) +
  (((-((2943270 : F) * B * d ^ 2 * f) + -((45 : F) * B * d ^ 2 * g ^ 3) + -((32589 : F) * B * d ^ 2 * g ^ 2) + (22032 : F) * B * d ^ 2 * g * t + -((1505844 : F) * B * d ^ 2 * g) + (3116880 : F) * B * d ^ 2 * t + (1897452 : F) * B * d ^ 2 + (1620 : F) * B * d * f ^ 2 * g) +
  ((116370 : F) * B * d * f ^ 2 + (3213 : F) * B * d * f * g ^ 2 + (234576 : F) * B * d * f * g + -((171450 : F) * B * d * f * t) + (2402244 : F) * B * d * f + (240 : F) * B * d * g ^ 3 + -((216 : F) * B * d * g ^ 2 * t) + (21546 : F) * B * d * g ^ 2)) +
  ((-((175446 : F) * B * d * g * t) + -((52974 : F) * B * d * g) + (19440 : F) * B * d * t ^ 2 + -((4208220 : F) * B * d * t) + (24300 : F) * B * d * x + -((18645876 : F) * B * d) + -((630 : F) * B * f ^ 3) + -((42 : F) * B * f ^ 2 * g ^ 2)) +
  ((-((6894 : F) * B * f ^ 2 * g) + (1260 : F) * B * f ^ 2 * t + -((164880 : F) * B * f ^ 2) + -((19 : F) * B * f * g ^ 3) + -((1887 : F) * B * f * g ^ 2) + (7128 : F) * B * f * g * t + -((11322 : F) * B * f * g) + (340110 : F) * B * f * t) + ((1368612 : F) * B * f + -((18 : F) * B * g ^ 3 * t) + -((95 : F) * B * g ^ 3) + (864 : F) * B * g ^ 2 * t + -((5433 : F) * B * g ^ 2) + -((324 : F) * B * g * t ^ 2) + (25002 : F) * B * g * t + -((1620 : F) * B * g * x)))))) +
  ((((-((67212 : F) * B * g) + -((89910 : F) * B * t ^ 2) + -((885528 : F) * B * t) + -((93150 : F) * B * x) + -((1620 : F) * B * u) + -((147672 : F) * B) + (93312 : F) * d ^ 6 + -((7020 : F) * d ^ 5 * f)) +
  (-((7020 : F) * d ^ 5 * g) + -((1066068 : F) * d ^ 5) + (522 : F) * d ^ 4 * f * g + (266814 : F) * d ^ 4 * f + (73350 : F) * d ^ 4 * g + -((225504 : F) * d ^ 4 * t) + (869940 : F) * d ^ 4 + -((19170 : F) * d ^ 3 * f ^ 2))) +
  ((-((17982 : F) * d ^ 3 * f * g) + (12852 : F) * d ^ 3 * f * t + -((622134 : F) * d ^ 3 * f) + (12852 : F) * d ^ 3 * g * t + -((56646 : F) * d ^ 3 * g) + (1195344 : F) * d ^ 3 * t + (2564892 : F) * d ^ 3 + (411 : F) * d ^ 2 * f ^ 3) +
  (((1287 : F) * d ^ 2 * f ^ 2 * g + (70776 : F) * d ^ 2 * f ^ 2 + -((702 : F) * d ^ 2 * f * g * t) + (25722 : F) * d ^ 2 * f * g + -((191646 : F) * d ^ 2 * f * t) + (203868 : F) * d ^ 2 * f + -((21654 : F) * d ^ 2 * g * t) + -((19260 : F) * d ^ 2 * g)) + ((56376 : F) * d ^ 2 * t ^ 2 + -((482436 : F) * d ^ 2 * t) + (29160 : F) * d ^ 2 * x + -((2887224 : F) * d ^ 2) + -((28 : F) * d * f ^ 3 * g) + -((2268 : F) * d * f ^ 3) + -((2616 : F) * d * f ^ 2 * g) + (7398 : F) * d * f ^ 2 * t)))) +
  (((-((70038 : F) * d * f ^ 2) + (3834 : F) * d * f * g * t + -((2766 : F) * d * f * g) + -((648 : F) * d * f * t ^ 2) + (186732 : F) * d * f * t + -((2025 : F) * d * f * x) + (326862 : F) * d * f + -((648 : F) * d * g * t ^ 2)) +
  ((-((11124 : F) * d * g * t) + -((2025 : F) * d * g * x) + (5518 : F) * d * g + -((57348 : F) * d * t ^ 2) + -((597024 : F) * d * t) + -((6480 : F) * d * x) + -((9720 : F) * d * u) + (208764 : F) * d) + ((9 : F) * f ^ 4 + (73 : F) * f ^ 3 * g + -((54 : F) * f ^ 3 * t) + (2889 : F) * f ^ 3 + -((108 : F) * f ^ 2 * g * t) + (393 : F) * f ^ 2 * g + -((9126 : F) * f ^ 2 * t) + -((5778 : F) * f ^ 2)))) +
  ((-((108 : F) * f * g * t ^ 2) + (216 : F) * f * g * t + (108 : F) * f * g * x + -((330 : F) * f * g) + (4536 : F) * f * t ^ 2 + (25434 : F) * f * t + (4455 : F) * f * x + (243 : F) * f * u) +
  ((-((19800 : F) * f) + -((1728 : F) * g * t ^ 2) + (1134 : F) * g * t + -((945 : F) * g * x) + (243 : F) * g * u + (296 : F) * g + -((648 : F) * t ^ 3) + -((56052 : F) * t ^ 2)) + (-((3240 : F) * t * x) + (25380 : F) * t + -((58320 : F) * x) + (8100 : F) * u + (21870 : F)))))))

noncomputable def cornerV8 {F : Type*} [Field F] (B d f g t x u : F) : F :=
  cornerNum8 B d f g t x u / (81 : F)

lemma cornerNum8_eq_zero_of_cornerV8 {F : Type*} [Field F] [CharZero F]
    {B d f g t x u : F} (h : cornerV8 B d f g t x u = 0) :
    cornerNum8 B d f g t x u = 0 := by
  unfold cornerV8 at h
  exact (div_eq_zero_iff.mp h).resolve_right (by norm_num)

def scaledD_0 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (9 : F) * d * t + (9 : F) * t + (3 : F) * c

def scaledD_1 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((75 : F) * b ^ 3 + -((36 : F) * b * d ^ 2) + (63 : F) * b * d + -((9 : F) * b * f) + (9 : F) * b * t + (129 : F) * b + (3 : F) * d * g + (3 : F) * g) +
  ((3 : F) * r))

def scaledD_2 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((-((45 : F) * b ^ 2 * d) + (180 : F) * b ^ 2 + (3 : F) * b * g + -((36 : F) * d ^ 2) + (3 : F) * d * f + (63 : F) * d + -((6 : F) * f) + (9 : F) * t) +
  ((3 : F) * s + -((3 : F))))

def scaledD_3 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((15 : F) * b ^ 3) + -((90 : F) * b * d) + (3 : F) * b * f + -((60 : F) * b * x) + (90 : F) * b + (3 : F) * g

def scaledD_4 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (3 : F) * t

def scaledD_5 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((6 : F) * b * d) + (9 : F) * b + g

def scaledD_6 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((3 : F) * b ^ 2) + -((6 : F) * d) + f + -((1 : F))

def scaledD_7 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((6 : F) * b)

def scaledD_8 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (3 : F) * d

def scaledD_9 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (3 : F) * b

def scaledD_10 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (3 : F)

def scaledD_11 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (0 : F)

def scaledD_12 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (3 : F)

def scaledOctic_0 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((90 : F) * b ^ 2) + (9 : F) * d ^ 2 + -((72 : F) * d) + (6 : F) * f + -((3 : F) * u) + (9 : F)

def scaledOctic_1 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (30 : F) * b * d + (15 : F) * b * x + -((90 : F) * b) + -((2 : F) * g)

def scaledOctic_2 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (15 : F) * b ^ 2 + (30 : F) * d + -((2 : F) * f) + (15 : F) * x + -((10 : F))

def scaledOctic_3 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (30 : F) * b

def scaledOctic_4 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((6 : F) * d) + -((3 : F) * x) + (9 : F)

def scaledOctic_5 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((6 : F) * b)

def scaledOctic_6 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((6 : F))

def scaledOctic_7 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (0 : F)

def scaledOctic_8 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (3 : F)

def scaledLast_0 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((-((90 : F) * b ^ 4) + -((270 : F) * b ^ 2 * d) + -((135 : F) * b ^ 2 * x) + (1710 : F) * b ^ 2 + -((36 : F) * d ^ 3) + (27 : F) * d ^ 2 * x + (162 : F) * d ^ 2 + -((54 : F) * d * f)) +
  ((45 : F) * d * x ^ 2 + -((81 : F) * d * x) + -((27 : F) * d * t) + (27 : F) * d * u + (612 : F) * d + (3 : F) * f ^ 2 + -((27 : F) * f * x) + -((54 : F) * f))) +
  (((9 : F) * x ^ 3 + -((135 : F) * x ^ 2) + -((9 : F) * x * t) + (18 : F) * x * u + -((18 : F) * x) + -((27 : F) * t) + (27 : F) * u + -((9 : F) * c)) +
  (-((48 : F)))))

def scaledLast_1 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((225 : F) * b ^ 3 + -((108 : F) * b * d ^ 2) + -((135 : F) * b * d * x) + (189 : F) * b * d + -((27 : F) * b * f) + -((45 : F) * b * x ^ 2) + -((135 : F) * b * x) + -((27 : F) * b * t)) +
  ((27 : F) * b * u + (387 : F) * b + (9 : F) * d * g + (9 : F) * g * x + (9 : F) * g + -((9 : F) * r)))

def scaledLast_2 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((-((135 : F) * b ^ 2 * d) + -((135 : F) * b ^ 2 * x) + (540 : F) * b ^ 2 + (9 : F) * b * g + -((108 : F) * d ^ 2) + (9 : F) * d * f + -((135 : F) * d * x) + (189 : F) * d) +
  ((9 : F) * f * x + -((18 : F) * f) + -((45 : F) * x ^ 2) + -((135 : F) * x) + -((27 : F) * t) + (27 : F) * u + -((9 : F) * s) + -((9 : F))))

def scaledLast_3 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((45 : F) * b ^ 3) + -((270 : F) * b * d) + (9 : F) * b * f + -((90 : F) * b * x) + (270 : F) * b + (9 : F) * g

def scaledLast_4 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (27 : F) * d * x + (9 : F) * x ^ 2 + -((108 : F) * x) + -((9 : F) * t) + (9 : F) * u

def scaledLast_5 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((18 : F) * b * d) + -((18 : F) * b * x) + (27 : F) * b + (3 : F) * g

def scaledLast_6 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((9 : F) * b ^ 2) + -((18 : F) * d) + (3 : F) * f + -((18 : F) * x) + -((3 : F))

def scaledLast_7 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((18 : F) * b)

def scaledLast_8 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (9 : F) * d + (9 : F) * x

def scaledLast_9 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (9 : F) * b

def scaledLast_10 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (9 : F)

def scaledLast_11 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (0 : F)

def scaledLast_12 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (9 : F)

def scaledS_0 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((-((3294 : F) * b ^ 6) + -((3780 : F) * b ^ 4 * d ^ 2) + (27405 : F) * b ^ 4 * d + -((720 : F) * b ^ 4 * f) + -((12150 : F) * b ^ 4 * x) + (270 : F) * b ^ 4 * t + -((270 : F) * b ^ 4 * u) + (68895 : F) * b ^ 4) +
  (((360 : F) * b ^ 3 * d * g + -((1620 : F) * b ^ 3 * g) + -((15390 : F) * b ^ 2 * d ^ 3) + (540 : F) * b ^ 2 * d ^ 2 * f + (3645 : F) * b ^ 2 * d ^ 2 * x + (64800 : F) * b ^ 2 * d ^ 2 + -((8910 : F) * b ^ 2 * d * f) + (4050 : F) * b ^ 2 * d * x ^ 2) +
  (-((17010 : F) * b ^ 2 * d * x) + (810 : F) * b ^ 2 * d * t + (1620 : F) * b ^ 2 * d * u + (91854 : F) * b ^ 2 * d + (315 : F) * b ^ 2 * f ^ 2 + -((1620 : F) * b ^ 2 * f * x) + -((8460 : F) * b ^ 2 * f) + (810 : F) * b ^ 2 * x ^ 3))) +
  (((-((44550 : F) * b ^ 2 * x ^ 2) + -((810 : F) * b ^ 2 * x * t) + (1215 : F) * b ^ 2 * x * u + -((405 : F) * b ^ 2 * x) + -((5130 : F) * b ^ 2 * t) + (7560 : F) * b ^ 2 * u + -((22986 : F) * b ^ 2) + (1080 : F) * b * d ^ 2 * g) +
  (-((1800 : F) * b * d * g) + -((108 : F) * b * g) + -((1080 : F) * b * x * r) + (297 : F) * d ^ 5 + -((243 : F) * d ^ 4 * x) + -((5805 : F) * d ^ 4) + (954 : F) * d ^ 3 * f + -((405 : F) * d ^ 3 * x ^ 2))) +
  (((2673 : F) * d ^ 3 * x + (108 : F) * d ^ 3 * t + -((351 : F) * d ^ 3 * u) + (12195 : F) * d ^ 3 + -((36 : F) * d ^ 2 * f ^ 2) + (81 : F) * d ^ 2 * f * x + -((4788 : F) * d ^ 2 * f) + -((81 : F) * d ^ 2 * x ^ 3)) +
  ((4455 : F) * d ^ 2 * x ^ 2 + (81 : F) * d ^ 2 * x * t + -((81 : F) * d ^ 2 * x * u) + -((5913 : F) * d ^ 2 * x) + -((486 : F) * d ^ 2 * t) + (2187 : F) * d ^ 2 * u + (33093 : F) * d ^ 2 + (486 : F) * d * f ^ 2)))) +
  (((-((270 : F) * d * f * x ^ 2) + -((1458 : F) * d * f * x) + (162 : F) * d * f * t + -((324 : F) * d * f * u) + -((5346 : F) * d * f) + (648 : F) * d * x ^ 3 + (135 : F) * d * x ^ 2 * u + -((10125 : F) * d * x ^ 2)) +
  ((-((648 : F) * d * x * t) + (1053 : F) * d * x * u + -((567 : F) * d * x) + (81 : F) * d * t ^ 2 + -((81 : F) * d * t * u) + -((1836 : F) * d * t) + (81 : F) * d * u ^ 2 + (3537 : F) * d * u) +
  (-((7749 : F) * d) + -((14 : F) * f ^ 3) + (162 : F) * f ^ 2 * x + -((9 : F) * f ^ 2 * t) + (9 : F) * f ^ 2 * u + (222 : F) * f ^ 2 + -((3 : F) * f * g ^ 2) + -((54 : F) * f * x ^ 3)))) +
  ((((810 : F) * f * x ^ 2 + (54 : F) * f * x * t + -((189 : F) * f * x * u) + (351 : F) * f * x + (162 : F) * f * t + -((324 : F) * f * u) + (660 : F) * f + (27 : F) * x ^ 3 * u) +
  (-((81 : F) * x ^ 3) + -((405 : F) * x ^ 2 * u) + (1215 : F) * x ^ 2 + -((27 : F) * x * t * u) + (81 : F) * x * t + (54 : F) * x * u ^ 2 + -((216 : F) * x * u) + (162 : F) * x)) +
  (((81 : F) * t ^ 2 + -((81 : F) * t * u) + (54 : F) * t * c + (144 : F) * t + (81 : F) * u ^ 2 + -((27 : F) * u * c) + -((387 : F) * u) + (27 : F) * s ^ 2) +
  ((401 : F))))))

def scaledS_1 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((756 : F) * b ^ 5 * d + (1350 : F) * b ^ 5 * x + (36099 : F) * b ^ 5 + -((90 : F) * b ^ 4 * g) + -((24030 : F) * b ^ 3 * d ^ 2) + (360 : F) * b ^ 3 * d * f + -((4050 : F) * b ^ 3 * d * x) + (40410 : F) * b ^ 3 * d) +
  (-((7830 : F) * b ^ 3 * f) + -((2025 : F) * b ^ 3 * x ^ 2) + -((49950 : F) * b ^ 3 * x) + (3105 : F) * b ^ 3 * u + (161568 : F) * b ^ 3 + (1350 : F) * b ^ 2 * d * g + (540 : F) * b ^ 2 * g * x + (3330 : F) * b ^ 2 * g)) +
  (((2673 : F) * b * d ^ 4 + (945 : F) * b * d ^ 3 * x + -((32778 : F) * b * d ^ 3) + (3834 : F) * b * d ^ 2 * f + -((1350 : F) * b * d ^ 2 * x ^ 2) + -((6075 : F) * b * d ^ 2 * x) + -((1377 : F) * b * d ^ 2 * u) + (37773 : F) * b * d ^ 2) +
  ((-((90 : F) * b * d * f ^ 2) + (2430 : F) * b * d * f * x + -((10062 : F) * b * d * f) + -((945 : F) * b * d * x ^ 3) + (6075 : F) * b * d * x ^ 2 + (675 : F) * b * d * x * t + -((1350 : F) * b * d * x * u) + -((24435 : F) * b * d * x)) +
  ((4131 : F) * b * d * u + (83160 : F) * b * d + -((45 : F) * b * f ^ 2 * x) + (513 : F) * b * f ^ 2 + (675 : F) * b * f * x ^ 2 + -((810 : F) * b * f * x) + -((243 : F) * b * f * u) + -((6804 : F) * b * f))))) +
  (((-((135 : F) * b * x ^ 4) + (2835 : F) * b * x ^ 3 + (135 : F) * b * x ^ 2 * t + -((405 : F) * b * x ^ 2 * u) + -((11475 : F) * b * x ^ 2) + -((405 : F) * b * x * t) + (810 : F) * b * x * u + (135 : F) * b * x * c) +
  (-((1080 : F) * b * x * s) + (315 : F) * b * x + (81 : F) * b * t ^ 2 + -((81 : F) * b * t * u) + (81 : F) * b * u ^ 2 + (3348 : F) * b * u + -((9639 : F) * b) + -((198 : F) * d ^ 3 * g))) +
  ((-((27 : F) * d ^ 2 * g * x) + (1296 : F) * d ^ 2 * g + -((162 : F) * d * f * g) + (90 : F) * d * g * x ^ 2 + (486 : F) * d * g * x + (81 : F) * d * g * u + (1746 : F) * d * g + (3 : F) * f ^ 2 * g) +
  ((-((108 : F) * f * g * x) + -((162 : F) * f * g) + (18 : F) * g * x ^ 3 + -((270 : F) * g * x ^ 2) + -((18 : F) * g * x * t) + (63 : F) * g * x * u + -((117 : F) * g * x) + (81 : F) * g * u) +
  (-((210 : F) * g) + (54 : F) * t * r + -((27 : F) * u * r))))))

def scaledS_2 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((1026 : F) * b ^ 6 + -((28620 : F) * b ^ 4 * d) + -((90 : F) * b ^ 4 * f) + -((12150 : F) * b ^ 4 * x) + (98235 : F) * b ^ 4 + (2070 : F) * b ^ 3 * g + (8100 : F) * b ^ 2 * d ^ 3 + (6480 : F) * b ^ 2 * d ^ 2 * x) +
  (-((70470 : F) * b ^ 2 * d ^ 2) + (4590 : F) * b ^ 2 * d * f + (2700 : F) * b ^ 2 * d * x ^ 2 + -((23490 : F) * b ^ 2 * d * x) + -((1620 : F) * b ^ 2 * d * u) + (64800 : F) * b ^ 2 * d + -((45 : F) * b ^ 2 * f ^ 2) + (2160 : F) * b ^ 2 * f * x)) +
  ((-((8820 : F) * b ^ 2 * f) + (540 : F) * b ^ 2 * x ^ 3 + (8775 : F) * b ^ 2 * x ^ 2 + (540 : F) * b ^ 2 * x * t + -((1080 : F) * b ^ 2 * x * u) + -((55620 : F) * b ^ 2 * x) + (6075 : F) * b ^ 2 * u + (60624 : F) * b ^ 2) +
  ((-((918 : F) * b * d ^ 2 * g) + -((675 : F) * b * d * g * x) + (2754 : F) * b * d * g + -((162 : F) * b * f * g) + -((225 : F) * b * g * x ^ 2) + (405 : F) * b * g * x + (81 : F) * b * g * u + (2232 : F) * b * g) +
  ((135 : F) * b * x * r + (2673 : F) * d ^ 4 + -((198 : F) * d ^ 3 * f) + (945 : F) * d ^ 3 * x + -((20538 : F) * d ^ 3) + -((27 : F) * d ^ 2 * f * x) + (4050 : F) * d ^ 2 * f + -((1350 : F) * d ^ 2 * x ^ 2))))) +
  (((-((8235 : F) * d ^ 2 * x) + -((1377 : F) * d ^ 2 * u) + (10125 : F) * d ^ 2 + -((252 : F) * d * f ^ 2) + (90 : F) * d * f * x ^ 2 + (2916 : F) * d * f * x + (81 : F) * d * f * u + -((2196 : F) * d * f)) +
  (((27 : F) * d * g ^ 2 + -((945 : F) * d * x ^ 3) + (2475 : F) * d * x ^ 2 + (675 : F) * d * x * t + -((1350 : F) * d * x * u) + -((17955 : F) * d * x) + (1971 : F) * d * u + (2880 : F) * d) +
  ((5 : F) * f ^ 3 + -((153 : F) * f ^ 2 * x) + (111 : F) * f ^ 2 + (18 : F) * f * x ^ 3 + (405 : F) * f * x ^ 2 + -((18 : F) * f * x * t) + (63 : F) * f * x * u + (1233 : F) * f * x))) +
  ((-((162 : F) * f * u) + -((210 : F) * f) + (18 : F) * g ^ 2 * x + (27 : F) * g ^ 2 + -((135 : F) * x ^ 4) + (2115 : F) * x ^ 3 + (135 : F) * x ^ 2 * t + -((405 : F) * x ^ 2 * u)) +
  ((-((675 : F) * x ^ 2) + (315 : F) * x * t + -((630 : F) * x * u) + (135 : F) * x * c + (1755 : F) * x + (81 : F) * t ^ 2 + -((81 : F) * t * u) + (54 : F) * t * s) +
  ((81 : F) * u ^ 2 + -((27 : F) * u * s) + -((311 : F)))))))

def scaledS_3 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((-((10044 : F) * b ^ 5) + (10260 : F) * b ^ 3 * d ^ 2 + (8100 : F) * b ^ 3 * d * x + -((101520 : F) * b ^ 3 * d) + (3150 : F) * b ^ 3 * f + (2700 : F) * b ^ 3 * x ^ 2 + -((41850 : F) * b ^ 3 * x) + -((540 : F) * b ^ 3 * u)) +
  (((69750 : F) * b ^ 3 + -((1080 : F) * b ^ 2 * d * g) + -((540 : F) * b ^ 2 * g * x) + (4050 : F) * b ^ 2 * g + (16200 : F) * b * d ^ 3 + -((918 : F) * b * d ^ 2 * f) + (12960 : F) * b * d ^ 2 * x + -((77760 : F) * b * d ^ 2)) +
  (-((675 : F) * b * d * f * x) + (9234 : F) * b * d * f + (5400 : F) * b * d * x ^ 2 + -((28080 : F) * b * d * x) + -((3240 : F) * b * d * u) + (32076 : F) * b * d + -((252 : F) * b * f ^ 2) + -((225 : F) * b * f * x ^ 2)))) +
  (((3645 : F) * b * f * x + (81 : F) * b * f * u + -((3168 : F) * b * f) + (27 : F) * b * g ^ 2 + (1080 : F) * b * x ^ 3 + (3600 : F) * b * x ^ 2 + -((1620 : F) * b * x * u) + (135 : F) * b * x * s) +
  ((-((16200 : F) * b * x) + (2700 : F) * b * u + (2880 : F) * b + -((918 : F) * d ^ 2 * g) + (54 : F) * d * f * g + -((675 : F) * d * g * x) + (1314 : F) * d * g + (36 : F) * f * g * x) +
  (-((108 : F) * f * g) + -((225 : F) * g * x ^ 2) + -((315 : F) * g * x) + (81 : F) * g * u + (135 : F) * x * r))))

def scaledS_4 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((5130 : F) * b ^ 4 * d + (2430 : F) * b ^ 4 * x + -((31455 : F) * b ^ 4) + -((360 : F) * b ^ 3 * g) + (26730 : F) * b ^ 2 * d ^ 2 + -((1080 : F) * b ^ 2 * d * f) + (25110 : F) * b ^ 2 * d * x + -((85050 : F) * b ^ 2 * d)) +
  (-((540 : F) * b ^ 2 * f * x) + (4860 : F) * b ^ 2 * f + (5805 : F) * b ^ 2 * x ^ 2 + -((35100 : F) * b ^ 2 * x) + -((405 : F) * b ^ 2 * u) + (14418 : F) * b ^ 2 + -((2160 : F) * b * d * g) + (54 : F) * b * f * g)) +
  ((-((1080 : F) * b * g * x) + (1800 : F) * b * g + -((189 : F) * d ^ 4) + -((189 : F) * d ^ 3 * x) + (6534 : F) * d ^ 3 + -((1080 : F) * d ^ 2 * f) + (270 : F) * d ^ 2 * x ^ 2 + (8343 : F) * d ^ 2 * x) +
  ((81 : F) * d ^ 2 * u + -((9369 : F) * d ^ 2) + (45 : F) * d * f ^ 2 + -((1161 : F) * d * f * x) + (1800 : F) * d * f + (189 : F) * d * x ^ 3 + (2565 : F) * d * x ^ 2 + -((135 : F) * d * x * t)))) +
  ((((270 : F) * d * x * u + -((5697 : F) * d * x) + -((243 : F) * d * u) + -((1602 : F) * d) + (27 : F) * f ^ 2 * x + -((81 : F) * f ^ 2) + -((360 : F) * f * x ^ 2) + (819 : F) * f * x) +
  ((108 : F) * f + (27 : F) * g ^ 2 + (27 : F) * x ^ 4 + (189 : F) * x ^ 3 + -((27 : F) * x ^ 2 * t) + (81 : F) * x ^ 2 * u + (2655 : F) * x ^ 2 + (405 : F) * x * t)) +
  ((-((810 : F) * x * u) + -((27 : F) * x * c) + (135 : F) * x * s + -((225 : F) * x) + (27 : F) * t ^ 2 + -((27 : F) * t * u) + (27 : F) * u ^ 2 + -((54 : F) * u)) +
  ((243 : F)))))

def scaledS_5 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((594 : F) * b ^ 5 + (14040 : F) * b ^ 3 * d + -((360 : F) * b ^ 3 * f) + (7020 : F) * b ^ 3 * x + -((25560 : F) * b ^ 3) + -((270 : F) * b ^ 2 * g) + -((1080 : F) * b * d ^ 3) + -((1620 : F) * b * d ^ 2 * x)) +
  ((21060 : F) * b * d ^ 2 + -((2160 : F) * b * d * f) + -((1080 : F) * b * d * x ^ 2) + (21060 : F) * b * d * x + -((19980 : F) * b * d) + (45 : F) * b * f ^ 2 + -((1080 : F) * b * f * x) + (1800 : F) * b * f)) +
  ((-((216 : F) * b * x ^ 3) + (4320 : F) * b * x ^ 2 + -((9990 : F) * b * x) + -((1926 : F) * b) + (54 : F) * d ^ 2 * g + (135 : F) * d * g * x + -((162 : F) * d * g) + (45 : F) * g * x ^ 2) +
  (-((405 : F) * g * x) + (27 : F) * g * u + -((36 : F) * g) + -((27 : F) * x * r))))

def scaledS_6 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((2970 : F) * b ^ 4 + -((1620 : F) * b ^ 2 * d ^ 2) + -((1620 : F) * b ^ 2 * d * x) + (14580 : F) * b ^ 2 * d + -((270 : F) * b ^ 2 * f) + -((540 : F) * b ^ 2 * x ^ 2) + (7290 : F) * b ^ 2 * x + -((4590 : F) * b ^ 2)) +
  (-((1080 : F) * d ^ 3) + (54 : F) * d ^ 2 * f + -((1620 : F) * d ^ 2 * x) + (2700 : F) * d ^ 2 + (135 : F) * d * f * x + -((162 : F) * d * f) + -((1080 : F) * d * x ^ 2) + (2700 : F) * d * x)) +
  (((324 : F) * d + -((9 : F) * f ^ 2) + (45 : F) * f * x ^ 2 + -((405 : F) * f * x) + (27 : F) * f * u + -((36 : F) * f) + (9 : F) * g ^ 2 + -((216 : F) * x ^ 3)) +
  ((900 : F) * x ^ 2 + -((27 : F) * x * s) + (162 : F) * x + -((90 : F)))))

def scaledS_7 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((-((1080 : F) * b ^ 3 * d) + -((540 : F) * b ^ 3 * x) + (4860 : F) * b ^ 3 + -((3240 : F) * b * d ^ 2) + -((3240 : F) * b * d * x) + (5400 : F) * b * d + -((540 : F) * b * x ^ 2) + (2700 : F) * b * x) +
  ((324 : F) * b + (18 : F) * f * g))

def scaledR_0 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((-((43254 : F) * b ^ 6 * d * t) + -((43254 : F) * b ^ 6 * t) + -((14418 : F) * b ^ 6 * c) + (41310 : F) * b ^ 4 * d ^ 3 * t + -((482355 : F) * b ^ 4 * d ^ 2 * t) + (13770 : F) * b ^ 4 * d ^ 2 * c + (11340 : F) * b ^ 4 * d * f * t + -((2430 : F) * b ^ 4 * d * t ^ 2)) +
  ((248670 : F) * b ^ 4 * d * t + -((174555 : F) * b ^ 4 * d * c) + (11340 : F) * b ^ 4 * f * t + (3780 : F) * b ^ 4 * f * c + -((2430 : F) * b ^ 4 * t ^ 2) + -((810 : F) * b ^ 4 * t * c) + (772335 : F) * b ^ 4 * t + (257445 : F) * b ^ 4 * c)) +
  ((-((3240 : F) * b ^ 3 * d ^ 2 * g * t) + (11340 : F) * b ^ 3 * d * g * t + -((1080 : F) * b ^ 3 * d * g * c) + (14580 : F) * b ^ 3 * g * t + (4860 : F) * b ^ 3 * g * c + (131220 : F) * b ^ 2 * d ^ 4 * t + -((4860 : F) * b ^ 2 * d ^ 3 * f * t) + -((634230 : F) * b ^ 2 * d ^ 3 * t)) +
  ((43740 : F) * b ^ 2 * d ^ 3 * c + (46170 : F) * b ^ 2 * d ^ 2 * f * t + -((1620 : F) * b ^ 2 * d ^ 2 * f * c) + -((29160 : F) * b ^ 2 * d ^ 2 * t ^ 2) + (33534 : F) * b ^ 2 * d ^ 2 * t + -((255150 : F) * b ^ 2 * d ^ 2 * c) + -((405 : F) * b ^ 2 * d * f ^ 2 * t) + -((8910 : F) * b ^ 2 * d * f * t)))) +
  ((((17010 : F) * b ^ 2 * d * f * c + (291600 : F) * b ^ 2 * d * x ^ 2 * t + -((4860 : F) * b ^ 2 * d * t ^ 2) + -((17010 : F) * b ^ 2 * d * t * c) + (828468 : F) * b ^ 2 * d * t + (266328 : F) * b ^ 2 * d * c + -((405 : F) * b ^ 2 * f ^ 2 * t) + -((135 : F) * b ^ 2 * f ^ 2 * c)) +
  (-((59940 : F) * b ^ 2 * f * t) + -((19980 : F) * b ^ 2 * f * c) + (291600 : F) * b ^ 2 * x ^ 2 * t + (97200 : F) * b ^ 2 * x ^ 2 * c + (24300 : F) * b ^ 2 * t ^ 2 + (810 : F) * b ^ 2 * t * c + (29484 : F) * b ^ 2 * t + -((2430 : F) * b ^ 2 * c ^ 2))) +
  (((9828 : F) * b ^ 2 * c + -((9720 : F) * b * d ^ 3 * g * t) + (6480 : F) * b * d ^ 2 * g * t + -((3240 : F) * b * d ^ 2 * g * c) + (17172 : F) * b * d * g * t + (5400 : F) * b * d * g * c + (9720 : F) * b * d * x * t * r + (972 : F) * b * g * t) +
  ((324 : F) * b * g * c + (9720 : F) * b * x * t * r + (3240 : F) * b * x * c * r + (243 : F) * d ^ 6 * t + (16038 : F) * d ^ 5 * t + (81 : F) * d ^ 5 * c + -((2268 : F) * d ^ 4 * f * t) + (1215 : F) * d ^ 4 * t ^ 2)))) +
  ((((-((35640 : F) * d ^ 4 * t) + (5265 : F) * d ^ 4 * c + (81 : F) * d ^ 3 * f ^ 2 * t + (1458 : F) * d ^ 3 * f * t + -((756 : F) * d ^ 3 * f * c) + -((9720 : F) * d ^ 3 * t ^ 2) + (1134 : F) * d ^ 3 * t * c + (38070 : F) * d ^ 3 * t) +
  (-((17145 : F) * d ^ 3 * c) + (567 : F) * d ^ 2 * f ^ 2 * t + (27 : F) * d ^ 2 * f ^ 2 * c + -((11826 : F) * d ^ 2 * f * t) + (1242 : F) * d ^ 2 * f * c + -((729 : F) * d ^ 2 * t ^ 3) + -((9720 : F) * d ^ 2 * t ^ 2) + -((8748 : F) * d ^ 2 * t * c))) +
  (((78570 : F) * d ^ 2 * t + (243 : F) * d ^ 2 * c ^ 2 + (29835 : F) * d ^ 2 * c + -((36 : F) * d * f ^ 3 * t) + (81 : F) * d * f ^ 2 * t ^ 2 + (1161 : F) * d * f ^ 2 * t + (162 : F) * d * f ^ 2 * c + (27 : F) * d * f * g ^ 2 * t) +
  ((486 : F) * d * f * t * c + -((14526 : F) * d * f * t) + -((5184 : F) * d * f * c) + -((1458 : F) * d * t ^ 3) + -((729 : F) * d * t ^ 2 * c) + (2106 : F) * d * t ^ 2 + -((4698 : F) * d * t * c) + -((243 : F) * d * t * s ^ 2)))) +
  (((-((10656 : F) * d * t) + -((1944 : F) * d * c ^ 2) + -((3645 : F) * d * c) + -((36 : F) * f ^ 3 * t) + -((12 : F) * f ^ 3 * c) + (81 : F) * f ^ 2 * t ^ 2 + (27 : F) * f ^ 2 * t * c + (675 : F) * f ^ 2 * t) +
  ((225 : F) * f ^ 2 * c + (27 : F) * f * g ^ 2 * t + (9 : F) * f * g ^ 2 * c + (486 : F) * f * t * c + (1026 : F) * f * t + (162 : F) * f * c ^ 2 + (342 : F) * f * c + -((729 : F) * t ^ 3))) +
  ((-((729 : F) * t ^ 2 * c) + (891 : F) * t ^ 2 + -((162 : F) * t * c ^ 2) + (1026 : F) * t * c + -((243 : F) * t * s ^ 2) + (279 : F) * t + (243 : F) * c ^ 2 + -((81 : F) * c * s ^ 2)) +
  ((93 : F) * c)))))

def scaledR_1 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((((-((360450 : F) * b ^ 9) + (517266 : F) * b ^ 7 * d ^ 2 + -((4666653 : F) * b ^ 7 * d) + (137754 : F) * b ^ 7 * f + -((63504 : F) * b ^ 7 * t) + (5816151 : F) * b ^ 7 + -((41418 : F) * b ^ 6 * d * g) + (107082 : F) * b ^ 6 * g) + (-((14418 : F) * b ^ 6 * r) + -((165240 : F) * b ^ 5 * d ^ 4) + (3477330 : F) * b ^ 5 * d ^ 3 + -((127170 : F) * b ^ 5 * d ^ 2 * f) + (68526 : F) * b ^ 5 * d ^ 2 * t + -((12541635 : F) * b ^ 5 * d ^ 2) + (1028295 : F) * b ^ 5 * d * f + -((981720 : F) * b ^ 5 * d * t))) +
  (((5832 : F) * b ^ 5 * d * c + (4558680 : F) * b ^ 5 * d + -((14715 : F) * b ^ 5 * f ^ 2) + (13770 : F) * b ^ 5 * f * t + -((1109295 : F) * b ^ 5 * f) + (2430000 : F) * b ^ 5 * x ^ 2 + -((2430 : F) * b ^ 5 * t ^ 2) + (724464 : F) * b ^ 5 * t) + (-((132597 : F) * b ^ 5 * c) + (11315835 : F) * b ^ 5 + (26730 : F) * b ^ 4 * d ^ 3 * g + -((322785 : F) * b ^ 4 * d ^ 2 * g) + (13770 : F) * b ^ 4 * d ^ 2 * r + (7020 : F) * b ^ 4 * d * f * g + -((4860 : F) * b ^ 4 * d * g * t) + (273510 : F) * b ^ 4 * d * g))) +
  (((-((174555 : F) * b ^ 4 * d * r) + -((10800 : F) * b ^ 4 * f * g) + (3780 : F) * b ^ 4 * f * r + (12960 : F) * b ^ 4 * g * t + -((270 : F) * b ^ 4 * g * c) + (474525 : F) * b ^ 4 * g + (81000 : F) * b ^ 4 * x * r + -((810 : F) * b ^ 4 * t * r)) + ((257445 : F) * b ^ 4 * r + -((522855 : F) * b ^ 3 * d ^ 5) + (19440 : F) * b ^ 3 * d ^ 4 * f + (4111965 : F) * b ^ 3 * d ^ 4 + -((388260 : F) * b ^ 3 * d ^ 3 * f) + (441450 : F) * b ^ 3 * d ^ 3 * t + -((7101891 : F) * b ^ 3 * d ^ 3) + (7155 : F) * b ^ 3 * d ^ 2 * f ^ 2)) +
  ((-((8100 : F) * b ^ 3 * d ^ 2 * f * t) + (1323810 : F) * b ^ 3 * d ^ 2 * f + -((1080 : F) * b ^ 3 * d ^ 2 * g ^ 2) + -((1166400 : F) * b ^ 3 * d ^ 2 * x ^ 2) + -((1719630 : F) * b ^ 3 * d ^ 2 * t) + (96390 : F) * b ^ 3 * d ^ 2 * c + -((4750623 : F) * b ^ 3 * d ^ 2) + -((49815 : F) * b ^ 3 * d * f ^ 2)) + ((113400 : F) * b ^ 3 * d * f * t + -((1080 : F) * b ^ 3 * d * f * c) + -((616734 : F) * b ^ 3 * d * f) + (3780 : F) * b ^ 3 * d * g ^ 2 + -((1080 : F) * b ^ 3 * d * g * r) + (2041200 : F) * b ^ 3 * d * x ^ 2 + -((57105 : F) * b ^ 3 * d * t ^ 2) + (42282 : F) * b ^ 3 * d * t)))) +
  ((((-((348030 : F) * b ^ 3 * d * c) + (11567367 : F) * b ^ 3 * d + (105 : F) * b ^ 3 * f ^ 3 + (270 : F) * b ^ 3 * f ^ 2 * t + (59760 : F) * b ^ 3 * f ^ 2 + (225 : F) * b ^ 3 * f * g ^ 2 + -((291600 : F) * b ^ 3 * f * x ^ 2) + -((47790 : F) * b ^ 3 * f * t)) + ((23490 : F) * b ^ 3 * f * c + -((880074 : F) * b ^ 3 * f) + (4860 : F) * b ^ 3 * g ^ 2 + (4860 : F) * b ^ 3 * g * r + (291600 : F) * b ^ 3 * x ^ 2 * t + (4179600 : F) * b ^ 3 * x ^ 2 + -((3645 : F) * b ^ 3 * t ^ 2) + -((18630 : F) * b ^ 3 * t * c))) +
  (((611442 : F) * b ^ 3 * t + -((23004 : F) * b ^ 3 * c) + -((2025 : F) * b ^ 3 * s ^ 2) + (424929 : F) * b ^ 3 + (82620 : F) * b ^ 2 * d ^ 4 * g + -((1620 : F) * b ^ 2 * d ^ 3 * f * g) + -((344250 : F) * b ^ 2 * d ^ 3 * g) + (43740 : F) * b ^ 2 * d ^ 3 * r) + ((25110 : F) * b ^ 2 * d ^ 2 * f * g + -((1620 : F) * b ^ 2 * d ^ 2 * f * r) + -((29160 : F) * b ^ 2 * d ^ 2 * g * t) + -((18630 : F) * b ^ 2 * d ^ 2 * g) + -((38880 : F) * b ^ 2 * d ^ 2 * x * r) + -((255150 : F) * b ^ 2 * d ^ 2 * r) + -((135 : F) * b ^ 2 * d * f ^ 2 * g) + -((19170 : F) * b ^ 2 * d * f * g)))) +
  ((((17010 : F) * b ^ 2 * d * f * r + (97200 : F) * b ^ 2 * d * g * x ^ 2 + (12960 : F) * b ^ 2 * d * g * t + -((5670 : F) * b ^ 2 * d * g * c) + (515160 : F) * b ^ 2 * d * g + (68040 : F) * b ^ 2 * d * x * r + -((17010 : F) * b ^ 2 * d * t * r) + (266328 : F) * b ^ 2 * d * r) + (-((135 : F) * b ^ 2 * f ^ 2 * g) + -((135 : F) * b ^ 2 * f ^ 2 * r) + -((20952 : F) * b ^ 2 * f * g) + -((9720 : F) * b ^ 2 * f * x * r) + -((19980 : F) * b ^ 2 * f * r) + (97200 : F) * b ^ 2 * g * x ^ 2 + (17172 : F) * b ^ 2 * g * t + (270 : F) * b ^ 2 * g * c)) +
  (((23760 : F) * b ^ 2 * g + (97200 : F) * b ^ 2 * x ^ 2 * r + (9720 : F) * b ^ 2 * x * t * r + (139320 : F) * b ^ 2 * x * r + (810 : F) * b ^ 2 * t * r + -((4860 : F) * b ^ 2 * c * r) + (9828 : F) * b ^ 2 * r + -((972 : F) * b * d ^ 7)) + ((-((61479 : F) * b * d ^ 6) + (8829 : F) * b * d ^ 5 * f + -((10206 : F) * b * d ^ 5 * t) + (319788 : F) * b * d ^ 5 + -((324 : F) * b * d ^ 4 * f ^ 2) + -((46575 : F) * b * d ^ 4 * f) + (199260 : F) * b * d ^ 4 * t + -((4779 : F) * b * d ^ 4 * c)) + (-((491670 : F) * b * d ^ 4) + (891 : F) * b * d ^ 3 * f ^ 2 + -((15390 : F) * b * d ^ 3 * f * t) + (107217 : F) * b * d ^ 3 * f + -((3240 : F) * b * d ^ 3 * g ^ 2) + (13608 : F) * b * d ^ 3 * t ^ 2 + -((252720 : F) * b * d ^ 3 * t) + (74034 : F) * b * d ^ 3 * c)))))) +
  (((((-((66960 : F) * b * d ^ 3) + (63 : F) * b * d ^ 2 * f ^ 3 + -((243 : F) * b * d ^ 2 * f ^ 2 * t) + -((1863 : F) * b * d ^ 2 * f ^ 2) + -((108 : F) * b * d ^ 2 * f * g ^ 2) + (36450 : F) * b * d ^ 2 * f * t + -((6642 : F) * b * d ^ 2 * f * c) + -((149067 : F) * b * d ^ 2 * f)) + ((2160 : F) * b * d ^ 2 * g ^ 2 + -((3240 : F) * b * d ^ 2 * g * r) + -((35721 : F) * b * d ^ 2 * t ^ 2) + (8262 : F) * b * d ^ 2 * t * c + -((340686 : F) * b * d ^ 2 * t) + -((124659 : F) * b * d ^ 2 * c) + (972 : F) * b * d ^ 2 * s ^ 2 + (1205244 : F) * b * d ^ 2)) +
  ((-((738 : F) * b * d * f ^ 3) + (324 : F) * b * d * f ^ 2 * t + (27243 : F) * b * d * f ^ 2 + (189 : F) * b * d * f * g ^ 2 + (2187 : F) * b * d * f * t ^ 2 + (15714 : F) * b * d * f * t + (20466 : F) * b * d * f * c + -((204795 : F) * b * d * f)) + ((5724 : F) * b * d * g ^ 2 + (3240 : F) * b * d * g * x * r + (5400 : F) * b * d * g * r + (9720 : F) * b * d * x * t * s + -((1458 : F) * b * d * t ^ 3) + -((66096 : F) * b * d * t ^ 2) + -((24786 : F) * b * d * t * c) + (24948 : F) * b * d * t))) +
  ((((810 : F) * b * d * c ^ 2 + -((79920 : F) * b * d * c) + -((1701 : F) * b * d * s ^ 2) + -((154782 : F) * b * d) + (36 : F) * b * f ^ 4 + -((117 : F) * b * f ^ 3 * t) + -((1191 : F) * b * f ^ 3) + -((27 : F) * b * f ^ 2 * g ^ 2)) + ((81 : F) * b * f ^ 2 * t ^ 2 + (1107 : F) * b * f ^ 2 * t + -((729 : F) * b * f ^ 2 * c) + (8649 : F) * b * f ^ 2 + (27 : F) * b * f * g ^ 2 * t + (387 : F) * b * f * g ^ 2 + (2187 : F) * b * f * t ^ 2 + (1458 : F) * b * f * t * c)) +
  ((-((1080 : F) * b * f * t) + (5832 : F) * b * f * c + (243 : F) * b * f * s ^ 2 + (14427 : F) * b * f + (324 : F) * b * g ^ 2 + (3240 : F) * b * g * x * r + (324 : F) * b * g * r + (9720 : F) * b * x * t * s) + (((3240 : F) * b * x * c * s + (3240 : F) * b * x * r ^ 2 + -((1458 : F) * b * t ^ 3) + -((729 : F) * b * t ^ 2 * c) + -((29241 : F) * b * t ^ 2) + -((20088 : F) * b * t * c) + -((243 : F) * b * t * s ^ 2) + (29574 : F) * b * t) + (-((2430 : F) * b * c ^ 2) + (15957 : F) * b * c + -((3483 : F) * b * s ^ 2) + (3999 : F) * b + (81 : F) * d ^ 6 * g + (5346 : F) * d ^ 5 * g + (81 : F) * d ^ 5 * r + -((756 : F) * d ^ 4 * f * g)))))) +
  (((((810 : F) * d ^ 4 * g * t + -((11880 : F) * d ^ 4 * g) + (5265 : F) * d ^ 4 * r + (27 : F) * d ^ 3 * f ^ 2 * g + (486 : F) * d ^ 3 * f * g + -((756 : F) * d ^ 3 * f * r) + -((6480 : F) * d ^ 3 * g * t) + (378 : F) * d ^ 3 * g * c) + ((12690 : F) * d ^ 3 * g + (1134 : F) * d ^ 3 * t * r + -((17145 : F) * d ^ 3 * r) + (189 : F) * d ^ 2 * f ^ 2 * g + (27 : F) * d ^ 2 * f ^ 2 * r + -((3942 : F) * d ^ 2 * f * g) + (1242 : F) * d ^ 2 * f * r + -((729 : F) * d ^ 2 * g * t ^ 2))) +
  ((-((6480 : F) * d ^ 2 * g * t) + -((2916 : F) * d ^ 2 * g * c) + (26190 : F) * d ^ 2 * g + -((8748 : F) * d ^ 2 * t * r) + (486 : F) * d ^ 2 * c * r + (29835 : F) * d ^ 2 * r + -((12 : F) * d * f ^ 3 * g) + (54 : F) * d * f ^ 2 * g * t) + ((387 : F) * d * f ^ 2 * g + (162 : F) * d * f ^ 2 * r + (9 : F) * d * f * g ^ 3 + (162 : F) * d * f * g * c + -((4842 : F) * d * f * g) + (486 : F) * d * f * t * r + -((5184 : F) * d * f * r) + -((1458 : F) * d * g * t ^ 2)))) +
  (((-((486 : F) * d * g * t * c) + (1404 : F) * d * g * t + -((1566 : F) * d * g * c) + -((81 : F) * d * g * s ^ 2) + -((3552 : F) * d * g) + -((729 : F) * d * t ^ 2 * r) + -((4698 : F) * d * t * r) + -((3888 : F) * d * c * r)) + (-((3645 : F) * d * r) + -((12 : F) * f ^ 3 * g) + -((12 : F) * f ^ 3 * r) + (54 : F) * f ^ 2 * g * t + (9 : F) * f ^ 2 * g * c + (225 : F) * f ^ 2 * g + (27 : F) * f ^ 2 * t * r + (225 : F) * f ^ 2 * r)) +
  (((9 : F) * f * g ^ 3 + (9 : F) * f * g ^ 2 * r + (162 : F) * f * g * c + (342 : F) * f * g + (486 : F) * f * t * r + (324 : F) * f * c * r + (342 : F) * f * r + -((729 : F) * g * t ^ 2)) + ((-((486 : F) * g * t * c) + (594 : F) * g * t + -((54 : F) * g * c ^ 2) + (342 : F) * g * c + -((81 : F) * g * s ^ 2) + (93 : F) * g + -((729 : F) * t ^ 2 * r) + -((324 : F) * t * c * r)) + ((1026 : F) * t * r + (486 : F) * c * r + -((81 : F) * s ^ 2 * r) + (93 : F) * r)))))))

def scaledR_2 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((((362070 : F) * b ^ 8 * d + -((2661255 : F) * b ^ 8) + -((21168 : F) * b ^ 7 * g) + -((276534 : F) * b ^ 6 * d ^ 3) + (6131052 : F) * b ^ 6 * d ^ 2 + -((115614 : F) * b ^ 6 * d * f) + (32562 : F) * b ^ 6 * d * t + -((22105764 : F) * b ^ 6 * d)) + ((774927 : F) * b ^ 6 * f + -((486729 : F) * b ^ 6 * t) + (972 : F) * b ^ 6 * c + -((14418 : F) * b ^ 6 * s) + (14256972 : F) * b ^ 6 + (39042 : F) * b ^ 5 * d ^ 2 * g + -((464940 : F) * b ^ 5 * d * g) + (5832 : F) * b ^ 5 * d * r)) +
  (((4590 : F) * b ^ 5 * f * g + -((1620 : F) * b ^ 5 * g * t) + (533088 : F) * b ^ 5 * g + -((132597 : F) * b ^ 5 * r) + -((1601775 : F) * b ^ 4 * d ^ 4) + (51030 : F) * b ^ 4 * d ^ 3 * f + (14240610 : F) * b ^ 4 * d ^ 3 + -((1050975 : F) * b ^ 4 * d ^ 2 * f)) + (((694980 : F) * b ^ 4 * d ^ 2 * t + (13770 : F) * b ^ 4 * d ^ 2 * s + -((31848552 : F) * b ^ 4 * d ^ 2) + (9045 : F) * b ^ 4 * d * f ^ 2 + -((4860 : F) * b ^ 4 * d * f * t) + (3240945 : F) * b ^ 4 * d * f + -((1350 : F) * b ^ 4 * d * g ^ 2) + -((1458000 : F) * b ^ 4 * d * x ^ 2)) + (-((2766150 : F) * b ^ 4 * d * t) + (106110 : F) * b ^ 4 * d * c + -((174555 : F) * b ^ 4 * d * s) + (12279816 : F) * b ^ 4 * d + -((58185 : F) * b ^ 4 * f ^ 2) + (82620 : F) * b ^ 4 * f * t + -((270 : F) * b ^ 4 * f * c) + (3780 : F) * b ^ 4 * f * s)))) +
  (((-((1431378 : F) * b ^ 4 * f) + (4590 : F) * b ^ 4 * g ^ 2 + -((270 : F) * b ^ 4 * g * r) + (5832000 : F) * b ^ 4 * x ^ 2 + (81000 : F) * b ^ 4 * x * s + -((30375 : F) * b ^ 4 * t ^ 2) + -((810 : F) * b ^ 4 * t * s) + (504468 : F) * b ^ 4 * t) + ((-((374355 : F) * b ^ 4 * c) + (257445 : F) * b ^ 4 * s + (3712608 : F) * b ^ 4 + (208710 : F) * b ^ 3 * d ^ 3 * g + -((3780 : F) * b ^ 3 * d ^ 2 * f * g) + -((929610 : F) * b ^ 3 * d ^ 2 * g) + (96390 : F) * b ^ 3 * d ^ 2 * r + (44820 : F) * b ^ 3 * d * f * g) + (-((1080 : F) * b ^ 3 * d * f * r) + -((41310 : F) * b ^ 3 * d * g * t) + -((1080 : F) * b ^ 3 * d * g * s) + (436374 : F) * b ^ 3 * d * g + -((48600 : F) * b ^ 3 * d * x * r) + -((348030 : F) * b ^ 3 * d * r) + (90 : F) * b ^ 3 * f ^ 2 * g + -((25650 : F) * b ^ 3 * f * g)))) +
  (((23490 : F) * b ^ 3 * f * r + (97200 : F) * b ^ 3 * g * x ^ 2 + (12150 : F) * b ^ 3 * g * t + -((6210 : F) * b ^ 3 * g * c) + (4860 : F) * b ^ 3 * g * s + (218394 : F) * b ^ 3 * g + (194400 : F) * b ^ 3 * x * r + -((18630 : F) * b ^ 3 * t * r)) + ((-((23004 : F) * b ^ 3 * r) + (21141 : F) * b ^ 2 * d ^ 6 + -((1185354 : F) * b ^ 2 * d ^ 5) + (127737 : F) * b ^ 2 * d ^ 4 * f + -((77517 : F) * b ^ 2 * d ^ 4 * t) + (6527385 : F) * b ^ 2 * d ^ 4 + -((2025 : F) * b ^ 2 * d ^ 3 * f ^ 2) + -((999702 : F) * b ^ 2 * d ^ 3 * f)) + ((958392 : F) * b ^ 2 * d ^ 3 * t + -((22680 : F) * b ^ 2 * d ^ 3 * c) + (43740 : F) * b ^ 2 * d ^ 3 * s + -((10014678 : F) * b ^ 2 * d ^ 3) + (35883 : F) * b ^ 2 * d ^ 2 * f ^ 2 + -((58806 : F) * b ^ 2 * d ^ 2 * f * t) + -((1620 : F) * b ^ 2 * d ^ 2 * f * s) + (1871667 : F) * b ^ 2 * d ^ 2 * f))))) +
  ((((-((6480 : F) * b ^ 2 * d ^ 2 * g ^ 2) + -((1166400 : F) * b ^ 2 * d ^ 2 * x ^ 2) + -((38880 : F) * b ^ 2 * d ^ 2 * x * s) + (26973 : F) * b ^ 2 * d ^ 2 * t ^ 2 + -((1836837 : F) * b ^ 2 * d ^ 2 * t) + (228420 : F) * b ^ 2 * d ^ 2 * c + -((255150 : F) * b ^ 2 * d ^ 2 * s) + (3549906 : F) * b ^ 2 * d ^ 2) + ((45 : F) * b ^ 2 * d * f ^ 3 + -((405 : F) * b ^ 2 * d * f ^ 2 * t) + -((89289 : F) * b ^ 2 * d * f ^ 2) + -((135 : F) * b ^ 2 * d * f * g ^ 2) + (97200 : F) * b ^ 2 * d * f * x ^ 2 + (189378 : F) * b ^ 2 * d * f * t + -((12960 : F) * b ^ 2 * d * f * c) + (17010 : F) * b ^ 2 * d * f * s)) +
  ((-((796824 : F) * b ^ 2 * d * f) + (4860 : F) * b ^ 2 * d * g ^ 2 + -((5670 : F) * b ^ 2 * d * g * r) + -((97200 : F) * b ^ 2 * d * x ^ 2 * t) + (2041200 : F) * b ^ 2 * d * x ^ 2 + (68040 : F) * b ^ 2 * d * x * s + -((106434 : F) * b ^ 2 * d * t ^ 2) + (9720 : F) * b ^ 2 * d * t * c) + ((-((17010 : F) * b ^ 2 * d * t * s) + -((315252 : F) * b ^ 2 * d * t) + -((383940 : F) * b ^ 2 * d * c) + (1215 : F) * b ^ 2 * d * s ^ 2 + (266328 : F) * b ^ 2 * d * s + -((225900 : F) * b ^ 2 * d) + (279 : F) * b ^ 2 * f ^ 3 + -((972 : F) * b ^ 2 * f ^ 2 * t)) + (-((135 : F) * b ^ 2 * f ^ 2 * s) + (44361 : F) * b ^ 2 * f ^ 2 + (540 : F) * b ^ 2 * f * g ^ 2 + -((194400 : F) * b ^ 2 * f * x ^ 2) + -((9720 : F) * b ^ 2 * f * x * s) + (2187 : F) * b ^ 2 * f * t ^ 2 + (15066 : F) * b ^ 2 * f * t + (39150 : F) * b ^ 2 * f * c)))) +
  (((-((19980 : F) * b ^ 2 * f * s) + -((13095 : F) * b ^ 2 * f) + (3024 : F) * b ^ 2 * g ^ 2 + (3240 : F) * b ^ 2 * g * x * r + (270 : F) * b ^ 2 * g * r + (194400 : F) * b ^ 2 * x ^ 2 * t + -((32400 : F) * b ^ 2 * x ^ 2 * c) + (97200 : F) * b ^ 2 * x ^ 2 * s) + ((-((97200 : F) * b ^ 2 * x ^ 2) + (9720 : F) * b ^ 2 * x * t * s + (139320 : F) * b ^ 2 * x * s + -((729 : F) * b ^ 2 * t ^ 3) + -((60507 : F) * b ^ 2 * t ^ 2) + -((36450 : F) * b ^ 2 * t * c) + (810 : F) * b ^ 2 * t * s + -((349191 : F) * b ^ 2 * t)) + ((405 : F) * b ^ 2 * c ^ 2 + -((4860 : F) * b ^ 2 * c * s) + -((128412 : F) * b ^ 2 * c) + -((4860 : F) * b ^ 2 * s ^ 2) + (9828 : F) * b ^ 2 * s + -((2430 : F) * b ^ 2 * r ^ 2) + (232596 : F) * b ^ 2 + -((3402 : F) * b * d ^ 5 * g)))) +
  (((105300 : F) * b * d ^ 4 * g + -((4779 : F) * b * d ^ 4 * r) + -((8370 : F) * b * d ^ 3 * f * g) + (9072 : F) * b * d ^ 3 * g * t + -((217080 : F) * b * d ^ 3 * g) + (74034 : F) * b * d ^ 3 * r + -((81 : F) * b * d ^ 2 * f ^ 2 * g) + (24030 : F) * b * d ^ 2 * f * g) + ((-((6642 : F) * b * d ^ 2 * f * r) + -((33534 : F) * b * d ^ 2 * g * t) + (2754 : F) * b * d ^ 2 * g * c + -((3240 : F) * b * d ^ 2 * g * s) + -((810 : F) * b * d ^ 2 * g) + -((38880 : F) * b * d ^ 2 * x * r) + (8262 : F) * b * d ^ 2 * t * r + -((124659 : F) * b * d ^ 2 * r)) + ((108 : F) * b * d * f ^ 2 * g + (1458 : F) * b * d * f * g * t + -((5238 : F) * b * d * f * g) + (3240 : F) * b * d * f * x * r + (20466 : F) * b * d * f * r + (3240 : F) * b * d * g * x * s + -((1458 : F) * b * d * g * t ^ 2) + -((27864 : F) * b * d * g * t))))))) +
  (((((-((8262 : F) * b * d * g * c) + (5400 : F) * b * d * g * s + (9720 : F) * b * d * g + (68040 : F) * b * d * x * r + -((24786 : F) * b * d * t * r) + (1620 : F) * b * d * c * r + -((79920 : F) * b * d * r) + -((39 : F) * b * f ^ 3 * g)) + ((54 : F) * b * f ^ 2 * g * t + (369 : F) * b * f ^ 2 * g + -((729 : F) * b * f ^ 2 * r) + (9 : F) * b * f * g ^ 3 + (1458 : F) * b * f * g * t + (486 : F) * b * f * g * c + -((1008 : F) * b * f * g) + -((6480 : F) * b * f * x * r))) +
  (((1458 : F) * b * f * t * r + (5832 : F) * b * f * r + (3240 : F) * b * g * x * s + -((1458 : F) * b * g * t ^ 2) + -((486 : F) * b * g * t * c) + -((18522 : F) * b * g * t) + -((6696 : F) * b * g * c) + -((81 : F) * b * g * s ^ 2)) + (((324 : F) * b * g * s + (9534 : F) * b * g + (9720 : F) * b * x * t * r + (6480 : F) * b * x * s * r + -((3240 : F) * b * x * r) + -((729 : F) * b * t ^ 2 * r) + -((20088 : F) * b * t * r) + -((4860 : F) * b * c * r)) + ((15957 : F) * b * r + -((972 : F) * d ^ 7) + (81 : F) * d ^ 6 * f + -((61479 : F) * d ^ 6) + (14175 : F) * d ^ 5 * f + -((10206 : F) * d ^ 5 * t) + (81 : F) * d ^ 5 * s + (316224 : F) * d ^ 5)))) +
  (((-((1080 : F) * d ^ 4 * f ^ 2) + (810 : F) * d ^ 4 * f * t + -((58455 : F) * d ^ 4 * f) + (135 : F) * d ^ 4 * g ^ 2 + (115020 : F) * d ^ 4 * t + -((4779 : F) * d ^ 4 * c) + (5265 : F) * d ^ 4 * s + -((723330 : F) * d ^ 4)) + (((27 : F) * d ^ 3 * f ^ 3 + (1377 : F) * d ^ 3 * f ^ 2 + -((12150 : F) * d ^ 3 * f * t) + (378 : F) * d ^ 3 * f * c + -((756 : F) * d ^ 3 * f * s) + (153171 : F) * d ^ 3 * f + -((1080 : F) * d ^ 3 * g ^ 2) + (378 : F) * d ^ 3 * g * r) + ((13608 : F) * d ^ 3 * t ^ 2 + (1134 : F) * d ^ 3 * t * s + -((190512 : F) * d ^ 3 * t) + (45954 : F) * d ^ 3 * c + -((17145 : F) * d ^ 3 * s) + (687420 : F) * d ^ 3 + (252 : F) * d ^ 2 * f ^ 3 + -((243 : F) * d ^ 2 * f ^ 2 * t)))) +
  (((27 : F) * d ^ 2 * f ^ 2 * s + -((6993 : F) * d ^ 2 * f ^ 2) + -((108 : F) * d ^ 2 * f * g ^ 2) + -((729 : F) * d ^ 2 * f * t ^ 2) + (23490 : F) * d ^ 2 * f * t + -((6318 : F) * d ^ 2 * f * c) + (1242 : F) * d ^ 2 * f * s + -((177525 : F) * d ^ 2 * f)) + ((-((243 : F) * d ^ 2 * g ^ 2 * t) + -((1080 : F) * d ^ 2 * g ^ 2) + -((2916 : F) * d ^ 2 * g * r) + -((16281 : F) * d ^ 2 * t ^ 2) + (8262 : F) * d ^ 2 * t * c + -((8748 : F) * d ^ 2 * t * s) + (9234 : F) * d ^ 2 * t + (486 : F) * d ^ 2 * c * s) + (-((80595 : F) * d ^ 2 * c) + (972 : F) * d ^ 2 * s ^ 2 + (29835 : F) * d ^ 2 * s + (243 : F) * d ^ 2 * r ^ 2 + -((107496 : F) * d ^ 2) + -((12 : F) * d * f ^ 4) + (36 : F) * d * f ^ 3 * t + -((351 : F) * d * f ^ 3)))))) +
  (((((18 : F) * d * f ^ 2 * g ^ 2 + (324 : F) * d * f ^ 2 * t + (162 : F) * d * f ^ 2 * c + (162 : F) * d * f ^ 2 * s + (15273 : F) * d * f ^ 2 + (189 : F) * d * f * g ^ 2 + (162 : F) * d * f * g * r + (729 : F) * d * f * t ^ 2) + (-((486 : F) * d * f * t * c) + (486 : F) * d * f * t * s + -((54 : F) * d * f * t) + (13500 : F) * d * f * c + -((81 : F) * d * f * s ^ 2) + -((5184 : F) * d * f * s) + (19749 : F) * d * f + -((486 : F) * d * g ^ 2 * t))) +
  ((-((81 : F) * d * g ^ 2 * c) + (234 : F) * d * g ^ 2 + -((486 : F) * d * g * t * r) + -((1566 : F) * d * g * r) + -((1458 : F) * d * t ^ 3) + -((729 : F) * d * t ^ 2 * s) + -((16524 : F) * d * t ^ 2) + -((11826 : F) * d * t * c)) + ((-((4698 : F) * d * t * s) + (15084 : F) * d * t + (810 : F) * d * c ^ 2 + -((3888 : F) * d * c * s) + (14040 : F) * d * c + -((1701 : F) * d * s ^ 2) + -((3645 : F) * d * s) + -((1944 : F) * d * r ^ 2)) + ((5598 : F) * d + (24 : F) * f ^ 4 + -((81 : F) * f ^ 3 * t) + (3 : F) * f ^ 3 * c + -((12 : F) * f ^ 3 * s) + -((438 : F) * f ^ 3) + -((9 : F) * f ^ 2 * g ^ 2) + (9 : F) * f ^ 2 * g * r)))) +
  ((((81 : F) * f ^ 2 * t ^ 2 + (27 : F) * f ^ 2 * t * s + -((81 : F) * f ^ 2 * t) + -((567 : F) * f ^ 2 * c) + (225 : F) * f ^ 2 * s + -((909 : F) * f ^ 2) + (27 : F) * f * g ^ 2 * t + (9 : F) * f * g ^ 2 * s) + ((-((9 : F) * f * g ^ 2) + (162 : F) * f * g * r + (1458 : F) * f * t ^ 2 + (972 : F) * f * t * c + (486 : F) * f * t * s + -((1458 : F) * f * t) + -((54 : F) * f * c ^ 2) + (324 : F) * f * c * s) + (-((1278 : F) * f * c) + (162 : F) * f * s ^ 2 + (342 : F) * f * s + (162 : F) * f * r ^ 2 + -((528 : F) * f) + -((243 : F) * g ^ 2 * t) + -((81 : F) * g ^ 2 * c) + (99 : F) * g ^ 2))) +
  ((-((486 : F) * g * t * r) + -((108 : F) * g * c * r) + (342 : F) * g * r + -((1458 : F) * t ^ 3) + -((729 : F) * t ^ 2 * c) + -((729 : F) * t ^ 2 * s) + (891 : F) * t ^ 2 + -((324 : F) * t * c * s)) + ((-((243 : F) * t * s ^ 2) + (1026 : F) * t * s + -((162 : F) * t * r ^ 2) + -((810 : F) * t) + -((270 : F) * c ^ 2) + (486 : F) * c * s + -((507 : F) * c) + -((81 : F) * s ^ 3)) + ((81 : F) * s ^ 2 + (93 : F) * s + (243 : F) * r ^ 2 + -((93 : F)))))))))

def scaledR_3 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((((96390 : F) * b ^ 9 + -((167994 : F) * b ^ 7 * d ^ 2) + (3988602 : F) * b ^ 7 * d + -((42984 : F) * b ^ 7 * f) + (288360 : F) * b ^ 7 * x + (6966 : F) * b ^ 7 * t + -((10183914 : F) * b ^ 7) + (16254 : F) * b ^ 6 * d * g) + (-((186543 : F) * b ^ 6 * g) + (972 : F) * b ^ 6 * r + -((2444904 : F) * b ^ 5 * d ^ 3) + (47142 : F) * b ^ 5 * d ^ 2 * f + -((275400 : F) * b ^ 5 * d ^ 2 * x) + (21090456 : F) * b ^ 5 * d ^ 2 + -((999216 : F) * b ^ 5 * d * f) + (3491100 : F) * b ^ 5 * d * x)) +
  (((486972 : F) * b ^ 5 * d * t + (5832 : F) * b ^ 5 * d * s + -((38151324 : F) * b ^ 5 * d) + (5265 : F) * b ^ 5 * f ^ 2 + -((75600 : F) * b ^ 5 * f * x) + -((1620 : F) * b ^ 5 * f * t) + (2267244 : F) * b ^ 5 * f + -((270 : F) * b ^ 5 * g ^ 2)) + ((-((1296000 : F) * b ^ 5 * x ^ 2) + (16200 : F) * b ^ 5 * x * t + -((5148900 : F) * b ^ 5 * x) + -((1507410 : F) * b ^ 5 * t) + (38232 : F) * b ^ 5 * c + -((132597 : F) * b ^ 5 * s) + (4031802 : F) * b ^ 5 + (280260 : F) * b ^ 4 * d ^ 2 * g) + (-((2700 : F) * b ^ 4 * d * f * g) + (21600 : F) * b ^ 4 * d * g * x + -((1127250 : F) * b ^ 4 * d * g) + (106110 : F) * b ^ 4 * d * r + (32400 : F) * b ^ 4 * f * g + -((270 : F) * b ^ 4 * f * r) + -((97200 : F) * b ^ 4 * g * x) + -((20250 : F) * b ^ 4 * g * t))))) +
  (((-((270 : F) * b ^ 4 * g * s) + (312336 : F) * b ^ 4 * g + -((16200 : F) * b ^ 4 * x * r) + -((374355 : F) * b ^ 4 * r) + (139320 : F) * b ^ 3 * d ^ 5 + -((4422600 : F) * b ^ 3 * d ^ 4) + (329130 : F) * b ^ 3 * d ^ 3 * f + -((874800 : F) * b ^ 3 * d ^ 3 * x)) + (-((158760 : F) * b ^ 3 * d ^ 3 * t) + (22115160 : F) * b ^ 3 * d ^ 3 + -((2835 : F) * b ^ 3 * d ^ 2 * f ^ 2) + (32400 : F) * b ^ 3 * d ^ 2 * f * x + -((2469150 : F) * b ^ 3 * d ^ 2 * f) + (388800 : F) * b ^ 3 * d ^ 2 * x ^ 2 + (5103000 : F) * b ^ 3 * d ^ 2 * x + (1934280 : F) * b ^ 3 * d ^ 2 * t)) +
  ((-((30780 : F) * b ^ 3 * d ^ 2 * c) + (96390 : F) * b ^ 3 * d ^ 2 * s + -((27283608 : F) * b ^ 3 * d ^ 2) + (55215 : F) * b ^ 3 * d * f ^ 2 + -((340200 : F) * b ^ 3 * d * f * x) + -((70470 : F) * b ^ 3 * d * f * t) + -((1080 : F) * b ^ 3 * d * f * s) + (3767904 : F) * b ^ 3 * d * f) + ((-((7425 : F) * b ^ 3 * d * g ^ 2) + -((3596400 : F) * b ^ 3 * d * x ^ 2) + (340200 : F) * b ^ 3 * d * x * t + -((48600 : F) * b ^ 3 * d * x * s) + -((5326560 : F) * b ^ 3 * d * x) + (19440 : F) * b ^ 3 * d * t ^ 2 + -((2860920 : F) * b ^ 3 * d * t) + (328860 : F) * b ^ 3 * d * c) + (-((348030 : F) * b ^ 3 * d * s) + (245754 : F) * b ^ 3 * d + (2700 : F) * b ^ 3 * f ^ 2 * x + -((135 : F) * b ^ 3 * f ^ 2 * t) + -((121950 : F) * b ^ 3 * f ^ 2) + -((45 : F) * b ^ 3 * f * g ^ 2) + (194400 : F) * b ^ 3 * f * x ^ 2 + (399600 : F) * b ^ 3 * f * x))))) +
  (((((177390 : F) * b ^ 3 * f * t + -((9450 : F) * b ^ 3 * f * c) + (23490 : F) * b ^ 3 * f * s + (71532 : F) * b ^ 3 * f + (4455 : F) * b ^ 3 * g ^ 2 + -((6210 : F) * b ^ 3 * g * r) + -((1944000 : F) * b ^ 3 * x ^ 3) + -((97200 : F) * b ^ 3 * x ^ 2 * t)) + ((1522800 : F) * b ^ 3 * x ^ 2 + -((16200 : F) * b ^ 3 * x * t) + (97200 : F) * b ^ 3 * x * c + (194400 : F) * b ^ 3 * x * s + -((196560 : F) * b ^ 3 * x) + -((77760 : F) * b ^ 3 * t ^ 2) + (3240 : F) * b ^ 3 * t * c + -((18630 : F) * b ^ 3 * t * s))) +
  ((-((1079838 : F) * b ^ 3 * t) + -((363150 : F) * b ^ 3 * c) + (405 : F) * b ^ 3 * s ^ 2 + -((23004 : F) * b ^ 3 * s) + -((1217232 : F) * b ^ 3) + -((25839 : F) * b ^ 2 * d ^ 4 * g) + (416664 : F) * b ^ 2 * d ^ 3 * g + -((22680 : F) * b ^ 2 * d ^ 3 * r)) + ((-((22842 : F) * b ^ 2 * d ^ 2 * f * g) + (64800 : F) * b ^ 2 * d ^ 2 * g * x + (17982 : F) * b ^ 2 * d ^ 2 * g * t + -((871479 : F) * b ^ 2 * d ^ 2 * g) + (228420 : F) * b ^ 2 * d ^ 2 * r + -((135 : F) * b ^ 2 * d * f ^ 2 * g) + (68526 : F) * b ^ 2 * d * f * g + -((12960 : F) * b ^ 2 * d * f * r)) + (-((32400 : F) * b ^ 2 * d * g * x ^ 2) + -((108000 : F) * b ^ 2 * d * g * x) + -((70956 : F) * b ^ 2 * d * g * t) + (3240 : F) * b ^ 2 * d * g * c + -((5670 : F) * b ^ 2 * d * g * s) + (47196 : F) * b ^ 2 * d * g + -((97200 : F) * b ^ 2 * d * x * r) + (9720 : F) * b ^ 2 * d * t * r)))) +
  (((-((383940 : F) * b ^ 2 * d * r) + -((324 : F) * b ^ 2 * f ^ 2 * g) + (1458 : F) * b ^ 2 * f * g * t + (5346 : F) * b ^ 2 * f * g + (3240 : F) * b ^ 2 * f * x * r + (39150 : F) * b ^ 2 * f * r + (64800 : F) * b ^ 2 * g * x ^ 2 + (3240 : F) * b ^ 2 * g * x * s) + ((-((6480 : F) * b ^ 2 * g * x) + -((729 : F) * b ^ 2 * g * t ^ 2) + -((40338 : F) * b ^ 2 * g * t) + -((12150 : F) * b ^ 2 * g * c) + (270 : F) * b ^ 2 * g * s + -((106677 : F) * b ^ 2 * g) + -((97200 : F) * b ^ 2 * x ^ 2 * r) + (97200 : F) * b ^ 2 * x * r) + (-((36450 : F) * b ^ 2 * t * r) + (810 : F) * b ^ 2 * c * r + -((4860 : F) * b ^ 2 * s * r) + -((128412 : F) * b ^ 2 * r) + (42282 : F) * b * d ^ 6 + -((3402 : F) * b * d ^ 5 * f) + -((1620 : F) * b * d ^ 5 * x) + -((991278 : F) * b * d ^ 5)))) +
  (((156654 : F) * b * d ^ 4 * f + -((105300 : F) * b * d ^ 4 * x) + -((155034 : F) * b * d ^ 4 * t) + -((4779 : F) * b * d ^ 4 * s) + (3455460 : F) * b * d ^ 4 + -((5940 : F) * b * d ^ 3 * f ^ 2) + (15120 : F) * b * d ^ 3 * f * x + (9072 : F) * b * d ^ 3 * f * t) + ((-((636984 : F) * b * d ^ 3 * f) + (1512 : F) * b * d ^ 3 * g ^ 2 + -((22680 : F) * b * d ^ 3 * x * t) + (342900 : F) * b * d ^ 3 * x + (826524 : F) * b * d ^ 3 * t + -((45360 : F) * b * d ^ 3 * c) + (74034 : F) * b * d ^ 3 * s + -((3455838 : F) * b * d ^ 3)) + (-((9 : F) * b * d ^ 2 * f ^ 3) + -((540 : F) * b * d ^ 2 * f ^ 2 * x) + (28026 : F) * b * d ^ 2 * f ^ 2 + -((24840 : F) * b * d ^ 2 * f * x) + -((83106 : F) * b * d ^ 2 * f * t) + (2754 : F) * b * d ^ 2 * f * c + -((6642 : F) * b * d ^ 2 * f * s) + (807732 : F) * b * d ^ 2 * f)))))) +
  (((((-((7209 : F) * b * d ^ 2 * g ^ 2) + (2754 : F) * b * d ^ 2 * g * r + (174960 : F) * b * d ^ 2 * x * t + -((9720 : F) * b * d ^ 2 * x * c) + -((38880 : F) * b * d ^ 2 * x * s) + -((596700 : F) * b * d ^ 2 * x) + (53946 : F) * b * d ^ 2 * t ^ 2 + (8262 : F) * b * d ^ 2 * t * s) + (-((535086 : F) * b * d ^ 2 * t) + (218700 : F) * b * d ^ 2 * c + -((124659 : F) * b * d ^ 2 * s) + -((424674 : F) * b * d ^ 2) + (342 : F) * b * d * f ^ 3 + -((3240 : F) * b * d * f ^ 2 * x) + (648 : F) * b * d * f ^ 2 * t + -((58050 : F) * b * d * f ^ 2))) +
  ((-((27 : F) * b * d * f * g ^ 2) + -((9720 : F) * b * d * f * x * t) + (3240 : F) * b * d * f * x * s + (103680 : F) * b * d * f * x + -((1458 : F) * b * d * f * t ^ 2) + (81972 : F) * b * d * f * t + -((22842 : F) * b * d * f * c) + (20466 : F) * b * d * f * s) + (((41580 : F) * b * d * f + -((486 : F) * b * d * g ^ 2 * t) + -((1944 : F) * b * d * g ^ 2) + -((8262 : F) * b * d * g * r) + (14580 : F) * b * d * x * t ^ 2 + (93960 : F) * b * d * x * t + (77760 : F) * b * d * x * c + (68040 : F) * b * d * x * s) + ((72900 : F) * b * d * x + -((50058 : F) * b * d * t ^ 2) + (19440 : F) * b * d * t * c + -((24786 : F) * b * d * t * s) + -((486324 : F) * b * d * t) + (1620 : F) * b * d * c * s + -((151308 : F) * b * d * c) + (2430 : F) * b * d * s ^ 2)))) +
  (((-((79920 : F) * b * d * s) + (810 : F) * b * d * r ^ 2 + (300114 : F) * b * d + -((21 : F) * b * f ^ 4) + (240 : F) * b * f ^ 3 * x + (36 : F) * b * f ^ 3 * t + (1209 : F) * b * f ^ 3 + (18 : F) * b * f ^ 2 * g ^ 2) + ((-((540 : F) * b * f ^ 2 * x * t) + -((4500 : F) * b * f ^ 2 * x) + -((2106 : F) * b * f ^ 2 * t) + (486 : F) * b * f ^ 2 * c + -((729 : F) * b * f ^ 2 * s) + -((414 : F) * b * f ^ 2) + -((180 : F) * b * f * g ^ 2 * x) + (513 : F) * b * f * g ^ 2) + ((486 : F) * b * f * g * r + -((9720 : F) * b * f * x * t) + -((6480 : F) * b * f * x * c) + -((6480 : F) * b * f * x * s) + -((6840 : F) * b * f * x) + (2916 : F) * b * f * t ^ 2 + -((486 : F) * b * f * t * c) + (1458 : F) * b * f * t * s))) +
  (((41742 : F) * b * f * t + (14364 : F) * b * f * c + -((81 : F) * b * f * s ^ 2) + (5832 : F) * b * f * s + -((26556 : F) * b * f) + -((486 : F) * b * g ^ 2 * t) + -((81 : F) * b * g ^ 2 * c) + -((2925 : F) * b * g ^ 2)) + (((3240 : F) * b * g * x * r + -((486 : F) * b * g * t * r) + -((6696 : F) * b * g * r) + (14580 : F) * b * x * t ^ 2 + (6480 : F) * b * x * t * c + (9720 : F) * b * x * t * s + -((20520 : F) * b * x * t) + -((9720 : F) * b * x * c)) + ((4860 : F) * b * x * s ^ 2 + -((3240 : F) * b * x * s) + -((1860 : F) * b * x) + -((1458 : F) * b * t ^ 3) + -((729 : F) * b * t ^ 2 * s) + -((54432 : F) * b * t ^ 2) + -((16200 : F) * b * t * c) + -((20088 : F) * b * t * s)))))) +
  (((((20430 : F) * b * t + (810 : F) * b * c ^ 2 + -((4860 : F) * b * c * s) + -((4320 : F) * b * c) + -((2430 : F) * b * s ^ 2) + (15957 : F) * b * s + -((2430 : F) * b * r ^ 2) + -((14070 : F) * b)) + (-((3402 : F) * d ^ 5 * g) + (270 : F) * d ^ 4 * f * g + (38340 : F) * d ^ 4 * g + -((4779 : F) * d ^ 4 * r) + -((4050 : F) * d ^ 3 * f * g) + (378 : F) * d ^ 3 * f * r + (9072 : F) * d ^ 3 * g * t + (378 : F) * d ^ 3 * g * s)) +
  ((-((63504 : F) * d ^ 3 * g) + (45954 : F) * d ^ 3 * r + -((81 : F) * d ^ 2 * f ^ 2 * g) + -((486 : F) * d ^ 2 * f * g * t) + (7830 : F) * d ^ 2 * f * g + -((6318 : F) * d ^ 2 * f * r) + -((27 : F) * d ^ 2 * g ^ 3) + -((10854 : F) * d ^ 2 * g * t)) + (((2754 : F) * d ^ 2 * g * c + -((2916 : F) * d ^ 2 * g * s) + (3078 : F) * d ^ 2 * g + (8262 : F) * d ^ 2 * t * r + (486 : F) * d ^ 2 * s * r + -((80595 : F) * d ^ 2 * r) + (12 : F) * d * f ^ 3 * g + (108 : F) * d * f ^ 2 * g) + ((162 : F) * d * f ^ 2 * r + (486 : F) * d * f * g * t + -((162 : F) * d * f * g * c) + (162 : F) * d * f * g * s + -((18 : F) * d * f * g) + -((486 : F) * d * f * t * r) + (13500 : F) * d * f * r + -((54 : F) * d * g ^ 3))))) +
  (((-((81 : F) * d * g ^ 2 * r) + -((1458 : F) * d * g * t ^ 2) + -((486 : F) * d * g * t * s) + -((11016 : F) * d * g * t) + -((3942 : F) * d * g * c) + -((1566 : F) * d * g * s) + (5028 : F) * d * g + -((11826 : F) * d * t * r)) + (((1620 : F) * d * c * r + -((3888 : F) * d * s * r) + (14040 : F) * d * r + -((27 : F) * f ^ 3 * g) + (3 : F) * f ^ 3 * r + (54 : F) * f ^ 2 * g * t + (9 : F) * f ^ 2 * g * s + -((27 : F) * f ^ 2 * g)) + (-((567 : F) * f ^ 2 * r) + (9 : F) * f * g ^ 3 + (972 : F) * f * g * t + (324 : F) * f * g * c + (162 : F) * f * g * s + -((486 : F) * f * g) + (972 : F) * f * t * r + -((108 : F) * f * c * r)))) +
  (((324 : F) * f * s * r + -((1278 : F) * f * r) + -((27 : F) * g ^ 3) + -((81 : F) * g ^ 2 * r) + -((1458 : F) * g * t ^ 2) + -((486 : F) * g * t * c) + -((486 : F) * g * t * s) + (594 : F) * g * t) + ((-((108 : F) * g * c * s) + -((81 : F) * g * s ^ 2) + (342 : F) * g * s + -((54 : F) * g * r ^ 2) + -((270 : F) * g) + -((729 : F) * t ^ 2 * r) + -((324 : F) * t * s * r) + -((540 : F) * c * r)) + ((486 : F) * s * r + -((507 : F) * r))))))))

def scaledR_4 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((((-((43740 : F) * b ^ 8 * d) + (816480 : F) * b ^ 8 + (2322 : F) * b ^ 7 * g + -((1738908 : F) * b ^ 6 * d ^ 2) + (16254 : F) * b ^ 6 * d * f + -((116640 : F) * b ^ 6 * d * x) + (12720429 : F) * b ^ 6 * d + -((289737 : F) * b ^ 6 * f)) + ((2651940 : F) * b ^ 6 * x + (103194 : F) * b ^ 6 * t + (972 : F) * b ^ 6 * s + -((15763086 : F) * b ^ 6) + (162324 : F) * b ^ 5 * d * g + -((540 : F) * b ^ 5 * f * g) + (5400 : F) * b ^ 5 * g * x + -((502470 : F) * b ^ 5 * g))) +
  (((38232 : F) * b ^ 5 * r + (299700 : F) * b ^ 4 * d ^ 4 + -((7173360 : F) * b ^ 4 * d ^ 3) + (358830 : F) * b ^ 4 * d ^ 2 * f + -((1927800 : F) * b ^ 4 * d ^ 2 * x) + -((129600 : F) * b ^ 4 * d ^ 2 * t) + (28556955 : F) * b ^ 4 * d ^ 2 + -((1350 : F) * b ^ 4 * d * f ^ 2)) + ((21600 : F) * b ^ 4 * d * f * x + -((2257605 : F) * b ^ 4 * d * f) + (486000 : F) * b ^ 4 * d * x ^ 2 + (6960600 : F) * b ^ 4 * d * x + (1369710 : F) * b ^ 4 * d * t + -((17010 : F) * b ^ 4 * d * c) + (106110 : F) * b ^ 4 * d * s + -((23564655 : F) * b ^ 4 * d)))) +
  ((((28890 : F) * b ^ 4 * f ^ 2 + -((469800 : F) * b ^ 4 * f * x) + -((25380 : F) * b ^ 4 * f * t) + -((270 : F) * b ^ 4 * f * s) + (2267406 : F) * b ^ 4 * f + -((3375 : F) * b ^ 4 * g ^ 2) + -((1944000 : F) * b ^ 4 * x ^ 2) + (372600 : F) * b ^ 4 * x * t) + (-((16200 : F) * b ^ 4 * x * s) + (460080 : F) * b ^ 4 * x + (4050 : F) * b ^ 4 * t ^ 2 + -((1664685 : F) * b ^ 4 * t) + (96795 : F) * b ^ 4 * c + -((374355 : F) * b ^ 4 * s) + -((6731775 : F) * b ^ 4) + -((52920 : F) * b ^ 3 * d ^ 3 * g))) +
  (((644760 : F) * b ^ 3 * d ^ 2 * g + -((30780 : F) * b ^ 3 * d ^ 2 * r) + -((23490 : F) * b ^ 3 * d * f * g) + (113400 : F) * b ^ 3 * d * g * x + (11880 : F) * b ^ 3 * d * g * t + -((953640 : F) * b ^ 3 * d * g) + (328860 : F) * b ^ 3 * d * r + -((45 : F) * b ^ 3 * f ^ 2 * g)) + (((59130 : F) * b ^ 3 * f * g + -((9450 : F) * b ^ 3 * f * r) + -((32400 : F) * b ^ 3 * g * x ^ 2) + -((5400 : F) * b ^ 3 * g * x) + -((46980 : F) * b ^ 3 * g * t) + (1080 : F) * b ^ 3 * g * c + -((6210 : F) * b ^ 3 * g * s) + -((359946 : F) * b ^ 3 * g)) + ((97200 : F) * b ^ 3 * x * r + (3240 : F) * b ^ 3 * t * r + -((363150 : F) * b ^ 3 * r) + (419175 : F) * b ^ 2 * d ^ 5 + -((25839 : F) * b ^ 2 * d ^ 4 * f) + (95580 : F) * b ^ 2 * d ^ 4 * x + -((4737690 : F) * b ^ 2 * d ^ 4) + (577044 : F) * b ^ 2 * d ^ 3 * f))))) +
  ((((-((1480680 : F) * b ^ 2 * d ^ 3 * x) + -((415530 : F) * b ^ 2 * d ^ 3 * t) + -((22680 : F) * b ^ 2 * d ^ 3 * s) + (12147651 : F) * b ^ 2 * d ^ 3 + -((14742 : F) * b ^ 2 * d ^ 2 * f ^ 2) + (132840 : F) * b ^ 2 * d ^ 2 * f * x + (16362 : F) * b ^ 2 * d ^ 2 * f * t + -((1957689 : F) * b ^ 2 * d ^ 2 * f)) + ((2997 : F) * b ^ 2 * d ^ 2 * g ^ 2 + (388800 : F) * b ^ 2 * d ^ 2 * x ^ 2 + -((165240 : F) * b ^ 2 * d ^ 2 * x * t) + (2493180 : F) * b ^ 2 * d ^ 2 * x + (1710720 : F) * b ^ 2 * d ^ 2 * t + -((85050 : F) * b ^ 2 * d ^ 2 * c) + (228420 : F) * b ^ 2 * d ^ 2 * s + -((6310224 : F) * b ^ 2 * d ^ 2))) +
  ((-((45 : F) * b ^ 2 * d * f ^ 3) + (79461 : F) * b ^ 2 * d * f ^ 2 + -((32400 : F) * b ^ 2 * d * f * x ^ 2) + -((409320 : F) * b ^ 2 * d * f * x) + -((124416 : F) * b ^ 2 * d * f * t) + (3240 : F) * b ^ 2 * d * f * c + -((12960 : F) * b ^ 2 * d * f * s) + (1386612 : F) * b ^ 2 * d * f) + ((-((11826 : F) * b ^ 2 * d * g ^ 2) + (3240 : F) * b ^ 2 * d * g * r + -((680400 : F) * b ^ 2 * d * x ^ 2) + (495720 : F) * b ^ 2 * d * x * t + -((32400 : F) * b ^ 2 * d * x * c) + -((97200 : F) * b ^ 2 * d * x * s) + (1598400 : F) * b ^ 2 * d * x + (37665 : F) * b ^ 2 * d * t ^ 2) + ((9720 : F) * b ^ 2 * d * t * s + -((728028 : F) * b ^ 2 * d * t) + (293220 : F) * b ^ 2 * d * c + -((383940 : F) * b ^ 2 * d * s) + -((3208581 : F) * b ^ 2 * d) + -((549 : F) * b ^ 2 * f ^ 3) + (14580 : F) * b ^ 2 * f ^ 2 * x + (1323 : F) * b ^ 2 * f ^ 2 * t)))) +
  (((-((67608 : F) * b ^ 2 * f ^ 2) + (243 : F) * b ^ 2 * f * g ^ 2 + (64800 : F) * b ^ 2 * f * x ^ 2 + -((29160 : F) * b ^ 2 * f * x * t) + (3240 : F) * b ^ 2 * f * x * s + -((116640 : F) * b ^ 2 * f * x) + -((729 : F) * b ^ 2 * f * t ^ 2) + (96822 : F) * b ^ 2 * f * t) + (-((14580 : F) * b ^ 2 * f * c) + (39150 : F) * b ^ 2 * f * s + (281691 : F) * b ^ 2 * f + -((243 : F) * b ^ 2 * g ^ 2 * t) + -((6723 : F) * b ^ 2 * g ^ 2) + -((12150 : F) * b ^ 2 * g * r) + -((97200 : F) * b ^ 2 * x ^ 2 * s) + (32400 : F) * b ^ 2 * x ^ 2)) +
  (((14580 : F) * b ^ 2 * x * t ^ 2 + (401760 : F) * b ^ 2 * x * t + (97200 : F) * b ^ 2 * x * c + (97200 : F) * b ^ 2 * x * s + -((319140 : F) * b ^ 2 * x) + -((67230 : F) * b ^ 2 * t ^ 2) + (2430 : F) * b ^ 2 * t * c + -((36450 : F) * b ^ 2 * t * s)) + ((-((656640 : F) * b ^ 2 * t) + (810 : F) * b ^ 2 * c * s + -((89424 : F) * b ^ 2 * c) + -((2430 : F) * b ^ 2 * s ^ 2) + -((128412 : F) * b ^ 2 * s) + (405 : F) * b ^ 2 * r ^ 2 + (85842 : F) * b ^ 2 + -((51678 : F) * b * d ^ 4 * g)) + ((3024 : F) * b * d ^ 3 * f * g + -((7560 : F) * b * d ^ 3 * g * x) + (275508 : F) * b * d ^ 3 * g + -((45360 : F) * b * d ^ 3 * r) + -((27702 : F) * b * d ^ 2 * f * g) + (2754 : F) * b * d ^ 2 * f * r + (58320 : F) * b * d ^ 2 * g * x + (32724 : F) * b * d ^ 2 * g * t)))))) +
  ((((((2754 : F) * b * d ^ 2 * g * s + -((178362 : F) * b * d ^ 2 * g) + -((9720 : F) * b * d ^ 2 * x * r) + (218700 : F) * b * d ^ 2 * r + (216 : F) * b * d * f ^ 2 * g + -((3240 : F) * b * d * f * g * x) + -((972 : F) * b * d * f * g * t) + (27324 : F) * b * d * f * g) + (-((22842 : F) * b * d * f * r) + -((54 : F) * b * d * g ^ 3) + (9720 : F) * b * d * g * x * t + (31320 : F) * b * d * g * x + -((27972 : F) * b * d * g * t) + (6480 : F) * b * d * g * c + -((8262 : F) * b * d * g * s) + -((162108 : F) * b * d * g))) +
  (((77760 : F) * b * d * x * r + (19440 : F) * b * d * t * r + (1620 : F) * b * d * s * r + -((151308 : F) * b * d * r) + (12 : F) * b * f ^ 3 * g + -((180 : F) * b * f ^ 2 * g * x) + -((702 : F) * b * f ^ 2 * g) + (486 : F) * b * f ^ 2 * r) + ((-((3240 : F) * b * f * g * x) + (1944 : F) * b * f * g * t + -((162 : F) * b * f * g * c) + (486 : F) * b * f * g * s + (13914 : F) * b * f * g + -((6480 : F) * b * f * x * r) + -((486 : F) * b * f * t * r) + (14364 : F) * b * f * r) + (-((54 : F) * b * g ^ 3) + -((81 : F) * b * g ^ 2 * r) + (9720 : F) * b * g * x * t + (2160 : F) * b * g * x * c + (3240 : F) * b * g * x * s + -((6840 : F) * b * g * x) + -((1458 : F) * b * g * t ^ 2) + -((486 : F) * b * g * t * s))))) +
  (((-((35964 : F) * b * g * t) + -((5400 : F) * b * g * c) + -((6696 : F) * b * g * s) + (6810 : F) * b * g + (9720 : F) * b * x * t * r + -((9720 : F) * b * x * r) + -((16200 : F) * b * t * r) + (1620 : F) * b * c * r) + (-((4860 : F) * b * s * r) + -((4320 : F) * b * r) + (22356 : F) * d ^ 6 + -((3483 : F) * d ^ 5 * f) + -((162 : F) * d ^ 5 * t) + -((249399 : F) * d ^ 5) + (135 : F) * d ^ 4 * f ^ 2 + (47412 : F) * d ^ 4 * f)) +
  ((-((56457 : F) * d ^ 4 * t) + -((81 : F) * d ^ 4 * c) + -((4779 : F) * d ^ 4 * s) + (809190 : F) * d ^ 4 + -((2214 : F) * d ^ 3 * f ^ 2) + (7182 : F) * d ^ 3 * f * t + (378 : F) * d ^ 3 * f * s + -((184221 : F) * d ^ 3 * f)) + (((1512 : F) * d ^ 3 * g ^ 2 + -((324 : F) * d ^ 3 * t ^ 2) + (177822 : F) * d ^ 3 * t + -((15714 : F) * d ^ 3 * c) + (45954 : F) * d ^ 3 * s + -((870291 : F) * d ^ 3) + -((36 : F) * d ^ 2 * f ^ 3) + -((216 : F) * d ^ 2 * f ^ 2 * t)) + ((12771 : F) * d ^ 2 * f ^ 2 + -((81 : F) * d ^ 2 * f * g ^ 2) + -((25650 : F) * d ^ 2 * f * t) + (2268 : F) * d ^ 2 * f * c + -((6318 : F) * d ^ 2 * f * s) + (215028 : F) * d ^ 2 * f + -((1809 : F) * d ^ 2 * g ^ 2) + (2754 : F) * d ^ 2 * g * r))))) +
  (((((10206 : F) * d ^ 2 * t ^ 2 + -((486 : F) * d ^ 2 * t * c) + (8262 : F) * d ^ 2 * t * s + -((145449 : F) * d ^ 2 * t) + (34749 : F) * d ^ 2 * c + (243 : F) * d ^ 2 * s ^ 2 + -((80595 : F) * d ^ 2 * s) + (186633 : F) * d ^ 2) + ((3 : F) * d * f ^ 4 + -((180 : F) * d * f ^ 3) + (891 : F) * d * f ^ 2 * t + -((81 : F) * d * f ^ 2 * c) + (162 : F) * d * f ^ 2 * s + -((17667 : F) * d * f ^ 2) + (81 : F) * d * f * g ^ 2 + -((162 : F) * d * f * g * r))) +
  ((-((729 : F) * d * f * t ^ 2) + -((486 : F) * d * f * t * s) + (23976 : F) * d * f * t + -((4914 : F) * d * f * c) + (13500 : F) * d * f * s + -((33447 : F) * d * f) + -((486 : F) * d * g ^ 2 * t) + -((81 : F) * d * g ^ 2 * s)) + ((-((1836 : F) * d * g ^ 2) + -((3942 : F) * d * g * r) + -((486 : F) * d * t ^ 3) + -((14661 : F) * d * t ^ 2) + (1458 : F) * d * t * c + -((11826 : F) * d * t * s) + (2430 : F) * d * t + -((162 : F) * d * c ^ 2)) + ((1620 : F) * d * c * s + -((12582 : F) * d * c) + -((1944 : F) * d * s ^ 2) + (14040 : F) * d * s + (810 : F) * d * r ^ 2 + -((12537 : F) * d) + -((6 : F) * f ^ 4) + -((3 : F) * f ^ 3 * t))))) +
  ((((3 : F) * f ^ 3 * s + (483 : F) * f ^ 3 + (9 : F) * f ^ 2 * g ^ 2 + (27 : F) * f ^ 2 * t ^ 2 + -((990 : F) * f ^ 2 * t) + (162 : F) * f ^ 2 * c + -((567 : F) * f ^ 2 * s) + (1503 : F) * f ^ 2) + ((9 : F) * f * g ^ 2 * t + (162 : F) * f * g ^ 2 + (324 : F) * f * g * r + (1458 : F) * f * t ^ 2 + (972 : F) * f * t * s + -((90 : F) * f * t) + -((108 : F) * f * c * s) + (1134 : F) * f * c)) +
  (((162 : F) * f * s ^ 2 + -((1278 : F) * f * s) + -((54 : F) * f * r ^ 2) + (1158 : F) * f + -((486 : F) * g ^ 2 * t) + -((81 : F) * g ^ 2 * c) + -((81 : F) * g ^ 2 * s) + (99 : F) * g ^ 2) + ((-((486 : F) * g * t * r) + -((108 : F) * g * s * r) + -((1215 : F) * t ^ 3) + -((243 : F) * t ^ 2 * c) + -((729 : F) * t ^ 2 * s) + (783 : F) * t ^ 2 + (324 : F) * t * c + -((243 : F) * t * s ^ 2)) + ((273 : F) * t + (243 : F) * c ^ 2 + -((540 : F) * c * s) + (567 : F) * c + (243 : F) * s ^ 2 + -((507 : F) * s) + -((270 : F) * r ^ 2) + (264 : F))))))))

def scaledR_5 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((((-((4860 : F) * b ^ 9) + -((658854 : F) * b ^ 7 * d) + (2322 : F) * b ^ 7 * f + -((19440 : F) * b ^ 7 * x) + (2784726 : F) * b ^ 7 + (34398 : F) * b ^ 6 * g + (289980 : F) * b ^ 5 * d ^ 3 + -((6046164 : F) * b ^ 5 * d ^ 2)) + ((199962 : F) * b ^ 5 * d * f + -((2122200 : F) * b ^ 5 * d * x) + -((53784 : F) * b ^ 5 * d * t) + (20542032 : F) * b ^ 5 * d + -((270 : F) * b ^ 5 * f ^ 2) + (5400 : F) * b ^ 5 * f * x + -((763614 : F) * b ^ 5 * f) + (162000 : F) * b ^ 5 * x ^ 2)) +
  (((7487100 : F) * b ^ 5 * x + (259848 : F) * b ^ 5 * t + -((3402 : F) * b ^ 5 * c) + (38232 : F) * b ^ 5 * s + -((12451752 : F) * b ^ 5) + -((41040 : F) * b ^ 4 * d ^ 2 * g) + (443610 : F) * b ^ 4 * d * g + -((17010 : F) * b ^ 4 * d * r)) + (-((8460 : F) * b ^ 4 * f * g) + (124200 : F) * b ^ 4 * g * x + (2700 : F) * b ^ 4 * g * t + -((540315 : F) * b ^ 4 * g) + (96795 : F) * b ^ 4 * r + (1037610 : F) * b ^ 3 * d ^ 4 + -((49680 : F) * b ^ 3 * d ^ 3 * f) + (453600 : F) * b ^ 3 * d ^ 3 * x))) +
  (((-((9555300 : F) * b ^ 3 * d ^ 3) + (856980 : F) * b ^ 3 * d ^ 2 * f + -((4568400 : F) * b ^ 3 * d ^ 2 * x) + -((387180 : F) * b ^ 3 * d ^ 2 * t) + -((30780 : F) * b ^ 3 * d ^ 2 * s) + (20635722 : F) * b ^ 3 * d ^ 2 + -((15795 : F) * b ^ 3 * d * f ^ 2) + (259200 : F) * b ^ 3 * d * f * x) + ((11880 : F) * b ^ 3 * d * f * t + -((2380860 : F) * b ^ 3 * d * f) + (1800 : F) * b ^ 3 * d * g ^ 2 + (777600 : F) * b ^ 3 * d * x ^ 2 + -((194400 : F) * b ^ 3 * d * x * t) + (7678800 : F) * b ^ 3 * d * x + (1661580 : F) * b ^ 3 * d * t + -((46980 : F) * b ^ 3 * d * c))) +
  (((328860 : F) * b ^ 3 * d * s + -((6843906 : F) * b ^ 3 * d) + -((15 : F) * b ^ 3 * f ^ 3) + (53460 : F) * b ^ 3 * f ^ 2 + -((32400 : F) * b ^ 3 * f * x ^ 2) + -((783000 : F) * b ^ 3 * f * x) + -((45360 : F) * b ^ 3 * f * t) + (1080 : F) * b ^ 3 * f * c) + (-((9450 : F) * b ^ 3 * f * s) + (960840 : F) * b ^ 3 * f + -((7020 : F) * b ^ 3 * g ^ 2) + (1080 : F) * b ^ 3 * g * r + (648000 : F) * b ^ 3 * x ^ 3 + -((680400 : F) * b ^ 3 * x ^ 2) + (729000 : F) * b ^ 3 * x * t + -((16200 : F) * b ^ 3 * x * c))))) +
  (((((97200 : F) * b ^ 3 * x * s + (2568240 : F) * b ^ 3 * x + -((810 : F) * b ^ 3 * t ^ 2) + (3240 : F) * b ^ 3 * t * s + -((1012176 : F) * b ^ 3 * t) + (107460 : F) * b ^ 3 * c + -((363150 : F) * b ^ 3 * s) + -((2675838 : F) * b ^ 3)) + (-((132030 : F) * b ^ 2 * d ^ 3 * g) + (5454 : F) * b ^ 2 * d ^ 2 * f * g + -((55080 : F) * b ^ 2 * d ^ 2 * g * x) + (549720 : F) * b ^ 2 * d ^ 2 * g + -((85050 : F) * b ^ 2 * d ^ 2 * r) + -((41472 : F) * b ^ 2 * d * f * g) + (3240 : F) * b ^ 2 * d * f * r + (165240 : F) * b ^ 2 * d * g * x)) +
  (((25110 : F) * b ^ 2 * d * g * t + (3240 : F) * b ^ 2 * d * g * s + -((227124 : F) * b ^ 2 * d * g) + -((38880 : F) * b ^ 2 * d * x * r) + (293220 : F) * b ^ 2 * d * r + (441 : F) * b ^ 2 * f ^ 2 * g + -((9720 : F) * b ^ 2 * f * g * x) + -((486 : F) * b ^ 2 * f * g * t)) + ((32274 : F) * b ^ 2 * f * g + -((14580 : F) * b ^ 2 * f * r) + -((27 : F) * b ^ 2 * g ^ 3) + (9720 : F) * b ^ 2 * g * x * t + (133920 : F) * b ^ 2 * g * x + -((44820 : F) * b ^ 2 * g * t) + (810 : F) * b ^ 2 * g * c + -((12150 : F) * b ^ 2 * g * s)))) +
  (((-((217908 : F) * b ^ 2 * g) + (106920 : F) * b ^ 2 * x * r + (2430 : F) * b ^ 2 * t * r + (810 : F) * b ^ 2 * s * r + -((89424 : F) * b ^ 2 * r) + (810 : F) * b * d ^ 6 + (339390 : F) * b * d ^ 5 + -((45144 : F) * b * d ^ 4 * f)) + ((95580 : F) * b * d ^ 4 * x + (3402 : F) * b * d ^ 4 * t + -((2266110 : F) * b * d ^ 4) + (1458 : F) * b * d ^ 3 * f ^ 2 + -((7560 : F) * b * d ^ 3 * f * x) + (379944 : F) * b * d ^ 3 * f + -((919080 : F) * b * d ^ 3 * x) + -((286092 : F) * b * d ^ 3 * t))) +
  (((2592 : F) * b * d ^ 3 * c + -((45360 : F) * b * d ^ 3 * s) + (4227822 : F) * b * d ^ 3 + -((18306 : F) * b * d ^ 2 * f ^ 2) + (126360 : F) * b * d ^ 2 * f * x + (25920 : F) * b * d ^ 2 * f * t + (2754 : F) * b * d ^ 2 * f * s + -((799956 : F) * b * d ^ 2 * f)) + ((4914 : F) * b * d ^ 2 * g ^ 2 + -((165240 : F) * b * d ^ 2 * x * t) + -((9720 : F) * b * d ^ 2 * x * s) + (1611900 : F) * b * d ^ 2 * x + (3402 : F) * b * d ^ 2 * t ^ 2 + (661122 : F) * b * d ^ 2 * t + -((60264 : F) * b * d ^ 2 * c) + (218700 : F) * b * d ^ 2 * s))))) +
  (((((-((2100492 : F) * b * d ^ 2) + (177 : F) * b * d * f ^ 3 + -((3240 : F) * b * d * f ^ 2 * x) + -((540 : F) * b * d * f ^ 2 * t) + (45099 : F) * b * d * f ^ 2 + -((180 : F) * b * d * f * g ^ 2) + (9720 : F) * b * d * f * x * t + -((270000 : F) * b * d * f * x)) + (-((65880 : F) * b * d * f * t) + (5508 : F) * b * d * f * c + -((22842 : F) * b * d * f * s) + (393246 : F) * b * d * f + (1620 : F) * b * d * g ^ 2 * x + -((3762 : F) * b * d * g ^ 2) + (6480 : F) * b * d * g * r + (236520 : F) * b * d * x * t)) +
  ((-((32400 : F) * b * d * x * c) + (77760 : F) * b * d * x * s + -((280800 : F) * b * d * x) + (18954 : F) * b * d * t ^ 2 + (19440 : F) * b * d * t * s + -((326592 : F) * b * d * t) + (70956 : F) * b * d * c + (972 : F) * b * d * s ^ 2) + (-((151308 : F) * b * d * s) + -((37572 : F) * b * d) + (3 : F) * b * f ^ 4 + -((60 : F) * b * f ^ 3 * x) + -((675 : F) * b * f ^ 3) + (11340 : F) * b * f ^ 2 * x + (1053 : F) * b * f ^ 2 * t + -((81 : F) * b * f ^ 2 * c)))) +
  ((((486 : F) * b * f ^ 2 * s + -((18531 : F) * b * f ^ 2) + (351 : F) * b * f * g ^ 2 + -((162 : F) * b * f * g * r) + -((19440 : F) * b * f * x * t) + (2160 : F) * b * f * x * c + -((6480 : F) * b * f * x * s) + (25560 : F) * b * f * x) + (-((486 : F) * b * f * t * s) + (31752 : F) * b * f * t + -((6372 : F) * b * f * c) + (14364 : F) * b * f * s + (3138 : F) * b * f + (1620 : F) * b * g ^ 2 * x + -((486 : F) * b * g ^ 2 * t) + -((81 : F) * b * g ^ 2 * s))) +
  ((-((5940 : F) * b * g ^ 2) + (3240 : F) * b * g * x * r + -((5400 : F) * b * g * r) + (14580 : F) * b * x * t ^ 2 + (9720 : F) * b * x * t * s + (10800 : F) * b * x * c + -((9720 : F) * b * x * s) + (10140 : F) * b * x) + (-((486 : F) * b * t ^ 3) + -((33858 : F) * b * t ^ 2) + -((16200 : F) * b * t * s) + (18144 : F) * b * t + -((162 : F) * b * c ^ 2) + (1620 : F) * b * c * s + (4914 : F) * b * c + -((2673 : F) * b * s ^ 2))))) +
  ((((-((4320 : F) * b * s) + (810 : F) * b * r ^ 2 + (7560 : F) * b + -((54 : F) * d ^ 5 * g) + -((18819 : F) * d ^ 4 * g) + -((81 : F) * d ^ 4 * r) + (2394 : F) * d ^ 3 * f * g + -((216 : F) * d ^ 3 * g * t)) + ((59274 : F) * d ^ 3 * g + -((15714 : F) * d ^ 3 * r) + -((72 : F) * d ^ 2 * f ^ 2 * g) + -((8550 : F) * d ^ 2 * f * g) + (2268 : F) * d ^ 2 * f * r + (6804 : F) * d ^ 2 * g * t + -((162 : F) * d ^ 2 * g * c) + (2754 : F) * d ^ 2 * g * s)) +
  ((-((48483 : F) * d ^ 2 * g) + -((486 : F) * d ^ 2 * t * r) + (34749 : F) * d ^ 2 * r + (297 : F) * d * f ^ 2 * g + -((81 : F) * d * f ^ 2 * r) + -((486 : F) * d * f * g * t) + -((162 : F) * d * f * g * s) + (7992 : F) * d * f * g) + (-((4914 : F) * d * f * r) + -((54 : F) * d * g ^ 3) + -((486 : F) * d * g * t ^ 2) + -((9774 : F) * d * g * t) + (486 : F) * d * g * c + -((3942 : F) * d * g * s) + (810 : F) * d * g + (1458 : F) * d * t * r))) +
  (((-((324 : F) * d * c * r) + (1620 : F) * d * s * r + -((12582 : F) * d * r) + -(f ^ 3 * g) + (18 : F) * f ^ 2 * g * t + -((330 : F) * f ^ 2 * g) + (162 : F) * f ^ 2 * r + (3 : F) * f * g ^ 3) + ((972 : F) * f * g * t + (324 : F) * f * g * s + -((30 : F) * f * g) + -((108 : F) * f * s * r) + (1134 : F) * f * r + -((54 : F) * g ^ 3) + -((81 : F) * g ^ 2 * r) + -((1215 : F) * g * t ^ 2))) +
  ((-((162 : F) * g * t * c) + -((486 : F) * g * t * s) + (522 : F) * g * t + (108 : F) * g * c + -((81 : F) * g * s ^ 2) + (91 : F) * g + -((243 : F) * t ^ 2 * r) + (324 : F) * t * r) + ((486 : F) * c * r + -((540 : F) * s * r) + (567 : F) * r))))))

def scaledR_6 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((-((99792 : F) * b ^ 8) + (157140 : F) * b ^ 6 * d ^ 2 + -((2305746 : F) * b ^ 6 * d) + (39852 : F) * b ^ 6 * f + -((764640 : F) * b ^ 6 * x) + -((8424 : F) * b ^ 6 * t) + (4290894 : F) * b ^ 6 + -((16848 : F) * b ^ 5 * d * g)) +
  (((81756 : F) * b ^ 5 * g + -((3402 : F) * b ^ 5 * r) + (1130760 : F) * b ^ 4 * d ^ 3 + -((39420 : F) * b ^ 4 * d ^ 2 * f) + (615600 : F) * b ^ 4 * d ^ 2 * x + -((9518580 : F) * b ^ 4 * d ^ 2) + (504900 : F) * b ^ 4 * d * f + -((6577200 : F) * b ^ 4 * d * x)) + (-((113400 : F) * b ^ 4 * d * t) + -((17010 : F) * b ^ 4 * d * s) + (16612830 : F) * b ^ 4 * d + -((4950 : F) * b ^ 4 * f ^ 2) + (189000 : F) * b ^ 4 * f * x + (2700 : F) * b ^ 4 * f * t + -((760005 : F) * b ^ 4 * f) + (450 : F) * b ^ 4 * g ^ 2))) +
  (((-((1069200 : F) * b ^ 4 * x ^ 2) + -((64800 : F) * b ^ 4 * x * t) + (7263000 : F) * b ^ 4 * x + (191700 : F) * b ^ 4 * t + -((10530 : F) * b ^ 4 * c) + (96795 : F) * b ^ 4 * s + -((4530420 : F) * b ^ 4) + -((123660 : F) * b ^ 3 * d ^ 2 * g)) + ((3600 : F) * b ^ 3 * d * f * g + -((64800 : F) * b ^ 3 * d * g * x) + (539100 : F) * b ^ 3 * d * g + -((46980 : F) * b ^ 3 * d * r) + -((13500 : F) * b ^ 3 * f * g) + (1080 : F) * b ^ 3 * f * r + (243000 : F) * b ^ 3 * g * x + -((540 : F) * b ^ 3 * g * t))) +
  (((1080 : F) * b ^ 3 * g * s + -((339336 : F) * b ^ 3 * g) + -((19440 : F) * b ^ 3 * x * r) + (107460 : F) * b ^ 3 * r + -((8748 : F) * b ^ 2 * d ^ 5) + (1180980 : F) * b ^ 2 * d ^ 4 + -((113130 : F) * b ^ 2 * d ^ 3 * f) + (907200 : F) * b ^ 2 * d ^ 3 * x) + (-((5855760 : F) * b ^ 2 * d ^ 3) + (2430 : F) * b ^ 2 * d ^ 2 * f ^ 2 + -((55080 : F) * b ^ 2 * d ^ 2 * f * x) + (722520 : F) * b ^ 2 * d ^ 2 * f + (97200 : F) * b ^ 2 * d ^ 2 * x ^ 2 + -((4374000 : F) * b ^ 2 * d ^ 2 * x) + -((335340 : F) * b ^ 2 * d ^ 2 * t) + (4860 : F) * b ^ 2 * d ^ 2 * c)))) +
  (((-((85050 : F) * b ^ 2 * d ^ 2 * s) + (7166556 : F) * b ^ 2 * d ^ 2 + -((24435 : F) * b ^ 2 * d * f ^ 2) + (456840 : F) * b ^ 2 * d * f * x + (15390 : F) * b ^ 2 * d * f * t + (3240 : F) * b ^ 2 * d * f * s + -((896238 : F) * b ^ 2 * d * f) + (4185 : F) * b ^ 2 * d * g ^ 2) +
  ((-((972000 : F) * b ^ 2 * d * x ^ 2) + -((388800 : F) * b ^ 2 * d * x * t) + -((38880 : F) * b ^ 2 * d * x * s) + (3026160 : F) * b ^ 2 * d * x + (4860 : F) * b ^ 2 * d * t ^ 2 + (660960 : F) * b ^ 2 * d * t + -((48600 : F) * b ^ 2 * d * c) + (293220 : F) * b ^ 2 * d * s) + (-((1822068 : F) * b ^ 2 * d) + (210 : F) * b ^ 2 * f ^ 3 + -((9720 : F) * b ^ 2 * f ^ 2 * x) + -((270 : F) * b ^ 2 * f ^ 2 * t) + (24480 : F) * b ^ 2 * f ^ 2 + -((90 : F) * b ^ 2 * f * g ^ 2) + (97200 : F) * b ^ 2 * f * x ^ 2 + (9720 : F) * b ^ 2 * f * x * t))) +
  (((-((287280 : F) * b ^ 2 * f * x) + -((15660 : F) * b ^ 2 * f * t) + (810 : F) * b ^ 2 * f * c + -((14580 : F) * b ^ 2 * f * s) + (170352 : F) * b ^ 2 * f + (1620 : F) * b ^ 2 * g ^ 2 * x + -((7470 : F) * b ^ 2 * g ^ 2) + (810 : F) * b ^ 2 * g * r) + (-((97200 : F) * b ^ 2 * x ^ 2 * t) + (64800 : F) * b ^ 2 * x ^ 2 + (324000 : F) * b ^ 2 * x * t + -((32400 : F) * b ^ 2 * x * c) + (106920 : F) * b ^ 2 * x * s + (86400 : F) * b ^ 2 * x + -((14580 : F) * b ^ 2 * t ^ 2) + (2430 : F) * b ^ 2 * t * s)) +
  ((-((252990 : F) * b ^ 2 * t) + (44550 : F) * b ^ 2 * c + (486 : F) * b ^ 2 * s ^ 2 + -((89424 : F) * b ^ 2 * s) + (106602 : F) * b ^ 2 + (1134 : F) * b * d ^ 4 * g + -((88884 : F) * b * d ^ 3 * g) + (2592 : F) * b * d ^ 3 * r) + ((7560 : F) * b * d ^ 2 * f * g + -((55080 : F) * b * d ^ 2 * g * x) + (2268 : F) * b * d ^ 2 * g * t + (210654 : F) * b * d ^ 2 * g + -((60264 : F) * b * d ^ 2 * r) + -((180 : F) * b * d * f ^ 2 * g) + (3240 : F) * b * d * f * g * x + -((20160 : F) * b * d * f * g)))))) +
  (((((5508 : F) * b * d * f * r + (78840 : F) * b * d * g * x + (12636 : F) * b * d * g * t + (6480 : F) * b * d * g * s + -((111312 : F) * b * d * g) + -((38880 : F) * b * d * x * r) + (70956 : F) * b * d * r + (351 : F) * b * f ^ 2 * g) +
  ((-((81 : F) * b * f ^ 2 * r) + -((6480 : F) * b * f * g * x) + -((162 : F) * b * f * g * s) + (10692 : F) * b * f * g + (3240 : F) * b * f * x * r + -((6372 : F) * b * f * r) + -((54 : F) * b * g ^ 3) + (9720 : F) * b * g * x * t) + ((3240 : F) * b * g * x * s + -((486 : F) * b * g * t ^ 2) + -((22572 : F) * b * g * t) + -((5400 : F) * b * g * s) + (5940 : F) * b * g + (9720 : F) * b * x * r + -((324 : F) * b * c * r) + (1620 : F) * b * s * r))) +
  ((((4914 : F) * b * r + (810 : F) * d ^ 6 + -((54 : F) * d ^ 5 * f) + (59670 : F) * d ^ 5 + -((12285 : F) * d ^ 4 * f) + (3402 : F) * d ^ 4 * t + -((81 : F) * d ^ 4 * s) + -((267246 : F) * d ^ 4)) + ((828 : F) * d ^ 3 * f ^ 2 + -((216 : F) * d ^ 3 * f * t) + (58230 : F) * d ^ 3 * f + -((36 : F) * d ^ 3 * g ^ 2) + -((11772 : F) * d ^ 3 * t) + (2592 : F) * d ^ 3 * c + -((15714 : F) * d ^ 3 * s) + (329742 : F) * d ^ 3)) +
  ((-((18 : F) * d ^ 2 * f ^ 3) + -((4644 : F) * d ^ 2 * f ^ 2) + -((162 : F) * d ^ 2 * f * c) + (2268 : F) * d ^ 2 * f * s + -((62181 : F) * d ^ 2 * f) + (1134 : F) * d ^ 2 * g ^ 2 + -((162 : F) * d ^ 2 * g * r) + (3402 : F) * d ^ 2 * t ^ 2) + (-((486 : F) * d ^ 2 * t * s) + (26730 : F) * d ^ 2 * t + -((5184 : F) * d ^ 2 * c) + (34749 : F) * d ^ 2 * s + -((148860 : F) * d ^ 2) + (186 : F) * d * f ^ 3 + -((54 : F) * d * f ^ 2 * t) + -((81 : F) * d * f ^ 2 * s))))) +
  ((((3249 : F) * d * f ^ 2 + -((99 : F) * d * f * g ^ 2) + -((486 : F) * d * f * t ^ 2) + -((2322 : F) * d * f * t) + -((486 : F) * d * f * c) + -((4914 : F) * d * f * s) + (25560 : F) * d * f + -((162 : F) * d * g ^ 2 * t)) +
  ((-((1629 : F) * d * g ^ 2) + (486 : F) * d * g * r + -((3726 : F) * d * t ^ 2) + (1458 : F) * d * t * s + (3672 : F) * d * t + -((324 : F) * d * c * s) + (10044 : F) * d * c + (972 : F) * d * s ^ 2) + (-((12582 : F) * d * s) + -((162 : F) * d * r ^ 2) + (13368 : F) * d + -((4 : F) * f ^ 4) + (12 : F) * f ^ 3 * t + -((29 : F) * f ^ 3) + (6 : F) * f ^ 2 * g ^ 2 + -((9 : F) * f ^ 2 * t)))) +
  ((((81 : F) * f ^ 2 * c + (162 : F) * f ^ 2 * s + -((1095 : F) * f ^ 2) + (159 : F) * f * g ^ 2 + (243 : F) * f * t ^ 2 + -((162 : F) * f * t * c) + -((450 : F) * f * t) + -((864 : F) * f * c)) + (-((81 : F) * f * s ^ 2) + (1134 : F) * f * s + -((1217 : F) * f) + -((405 : F) * g ^ 2 * t) + -((27 : F) * g ^ 2 * c) + -((81 : F) * g ^ 2 * s) + (87 : F) * g ^ 2 + -((162 : F) * g * t * r))) +
  (((108 : F) * g * r + -((486 : F) * t ^ 3) + -((243 : F) * t ^ 2 * s) + (486 : F) * t ^ 2 + (324 : F) * t * s + -((444 : F) * t) + -((162 : F) * c ^ 2) + (486 : F) * c * s) + (-((594 : F) * c) + -((243 : F) * s ^ 2) + (567 : F) * s + (243 : F) * r ^ 2 + -((328 : F))))))))

def scaledR_7 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((((47304 : F) * b ^ 7 * d + -((300996 : F) * b ^ 7) + -((2808 : F) * b ^ 6 * g) + (602640 : F) * b ^ 5 * d ^ 2 + -((16848 : F) * b ^ 5 * d * f) + (340200 : F) * b ^ 5 * d * x + -((3312252 : F) * b ^ 5 * d) + (77760 : F) * b ^ 5 * f) +
  (-((1935900 : F) * b ^ 5 * x) + -((1944 : F) * b ^ 5 * t) + -((3402 : F) * b ^ 5 * s) + (3377700 : F) * b ^ 5 + -((35640 : F) * b ^ 4 * d * g) + (900 : F) * b ^ 4 * f * g + -((21600 : F) * b ^ 4 * g * x) + (54180 : F) * b ^ 4 * g)) +
  ((-((10530 : F) * b ^ 4 * r) + -((24300 : F) * b ^ 3 * d ^ 4) + (1555200 : F) * b ^ 3 * d ^ 3 + -((104220 : F) * b ^ 3 * d ^ 2 * f) + (1701000 : F) * b ^ 3 * d ^ 2 * x + -((6480 : F) * b ^ 3 * d ^ 2 * t) + -((6367680 : F) * b ^ 3 * d ^ 2) + (1800 : F) * b ^ 3 * d * f ^ 2) +
  ((-((64800 : F) * b ^ 3 * d * f * x) + (462960 : F) * b ^ 3 * d * f + (388800 : F) * b ^ 3 * d * x ^ 2 + -((5864400 : F) * b ^ 3 * d * x) + (12960 : F) * b ^ 3 * d * t + (3240 : F) * b ^ 3 * d * c + -((46980 : F) * b ^ 3 * d * s) + (5835420 : F) * b ^ 3 * d) + (-((4590 : F) * b ^ 3 * f ^ 2) + (291600 : F) * b ^ 3 * f * x + -((3780 : F) * b ^ 3 * f * t) + (1080 : F) * b ^ 3 * f * s + -((392256 : F) * b ^ 3 * f) + -((90 : F) * b ^ 3 * g ^ 2) + -((1263600 : F) * b ^ 3 * x ^ 2) + -((48600 : F) * b ^ 3 * x * t))))) +
  (((-((19440 : F) * b ^ 3 * x * s) + (1788480 : F) * b ^ 3 * x + (1620 : F) * b ^ 3 * t ^ 2 + (18360 : F) * b ^ 3 * t + -((14580 : F) * b ^ 3 * c) + (107460 : F) * b ^ 3 * s + -((279180 : F) * b ^ 3) + -((105300 : F) * b ^ 2 * d ^ 2 * g)) +
  ((4860 : F) * b ^ 2 * d ^ 2 * r + (5130 : F) * b ^ 2 * d * f * g + -((129600 : F) * b ^ 2 * d * g * x) + (3240 : F) * b ^ 2 * d * g * t + (209520 : F) * b ^ 2 * d * g + -((48600 : F) * b ^ 2 * d * r) + -((90 : F) * b ^ 2 * f ^ 2 * g) + (3240 : F) * b ^ 2 * f * g * x)) +
  ((-((5220 : F) * b ^ 2 * f * g) + (810 : F) * b ^ 2 * f * r + -((32400 : F) * b ^ 2 * g * x ^ 2) + (108000 : F) * b ^ 2 * g * x + -((9720 : F) * b ^ 2 * g * t) + (810 : F) * b ^ 2 * g * s + -((84978 : F) * b ^ 2 * g) + -((38880 : F) * b ^ 2 * x * r)) +
  (((44550 : F) * b ^ 2 * r + -((17496 : F) * b * d ^ 5) + (1134 : F) * b * d ^ 4 * f + (1620 : F) * b * d ^ 4 * x + (409860 : F) * b * d ^ 4 + -((57564 : F) * b * d ^ 3 * f) + (314280 : F) * b * d ^ 3 * x + (2592 : F) * b * d ^ 3 * s) + (-((1223208 : F) * b * d ^ 3) + (2592 : F) * b * d ^ 2 * f ^ 2 + -((45360 : F) * b * d ^ 2 * f * x) + (2268 : F) * b * d ^ 2 * f * t + (185814 : F) * b * d ^ 2 * f + (378 : F) * b * d ^ 2 * g ^ 2 + (9720 : F) * b * d ^ 2 * x * t + -((694980 : F) * b * d ^ 2 * x)))))) +
  (((((9720 : F) * b * d ^ 2 * c + -((60264 : F) * b * d ^ 2 * s) + (1070172 : F) * b * d ^ 2 + -((60 : F) * b * d * f ^ 3) + (1620 : F) * b * d * f ^ 2 * x + -((6516 : F) * b * d * f ^ 2) + (98280 : F) * b * d * f * x + -((6804 : F) * b * d * f * t)) +
  ((5508 : F) * b * d * f * s + -((192636 : F) * b * d * f) + (2106 : F) * b * d * g ^ 2 + -((29160 : F) * b * d * x * t) + (6480 : F) * b * d * x * c + -((38880 : F) * b * d * x * s) + (251640 : F) * b * d * x + (9720 : F) * b * d * t ^ 2)) +
  (((29160 : F) * b * d * t + -((16200 : F) * b * d * c) + (70956 : F) * b * d * s + (44988 : F) * b * d + -((21 : F) * b * f ^ 3) + -((3240 : F) * b * f ^ 2 * x) + (432 : F) * b * f ^ 2 * t + -((81 : F) * b * f ^ 2 * s)) +
  (((8568 : F) * b * f ^ 2 + -((18 : F) * b * f * g ^ 2) + (3240 : F) * b * f * x * s + -((22680 : F) * b * f * x) + -((486 : F) * b * f * t ^ 2) + -((6372 : F) * b * f * t) + -((6372 : F) * b * f * s) + -((3384 : F) * b * f)) + ((1620 : F) * b * g ^ 2 * x + -((162 : F) * b * g ^ 2 * t) + -((3762 : F) * b * g ^ 2) + (4860 : F) * b * x * t ^ 2 + -((6480 : F) * b * x * t) + -((9720 : F) * b * x * c) + (9720 : F) * b * x * s + -((11340 : F) * b * x))))) +
  (((-((8100 : F) * b * t ^ 2) + (6588 : F) * b * t + -((324 : F) * b * c * s) + -((972 : F) * b * c) + (972 : F) * b * s ^ 2 + (4914 : F) * b * s + -((162 : F) * b * r ^ 2) + -((8160 : F) * b)) +
  (((1134 : F) * d ^ 4 * g + -((72 : F) * d ^ 3 * f * g) + -((3924 : F) * d ^ 3 * g) + (2592 : F) * d ^ 3 * r + -((162 : F) * d ^ 2 * f * r) + (2268 : F) * d ^ 2 * g * t + -((162 : F) * d ^ 2 * g * s) + (8910 : F) * d ^ 2 * g) + (-((5184 : F) * d ^ 2 * r) + -((18 : F) * d * f ^ 2 * g) + -((324 : F) * d * f * g * t) + -((774 : F) * d * f * g) + -((486 : F) * d * f * r) + -((18 : F) * d * g ^ 3) + -((2484 : F) * d * g * t) + (486 : F) * d * g * s))) +
  (((1224 : F) * d * g + -((324 : F) * d * s * r) + (10044 : F) * d * r + (4 : F) * f ^ 3 * g + -((3 : F) * f ^ 2 * g) + (81 : F) * f ^ 2 * r + (162 : F) * f * g * t + -((54 : F) * f * g * c)) +
  ((-((150 : F) * f * g) + -((162 : F) * f * t * r) + -((864 : F) * f * r) + -((45 : F) * g ^ 3) + -((27 : F) * g ^ 2 * r) + -((486 : F) * g * t ^ 2) + -((162 : F) * g * t * s) + (324 : F) * g * t) + ((108 : F) * g * s + -((148 : F) * g) + -((324 : F) * c * r) + (486 : F) * s * r + -((594 : F) * r)))))))

def scaledR_8 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((((5913 : F) * b ^ 8 + (142560 : F) * b ^ 6 * d + -((2808 : F) * b ^ 6 * f) + (68040 : F) * b ^ 6 * x + -((409239 : F) * b ^ 6) + -((648 : F) * b ^ 5 * g) + -((12150 : F) * b ^ 4 * d ^ 3) + (670680 : F) * b ^ 4 * d ^ 2) +
  (-((24570 : F) * b ^ 4 * d * f) + (939600 : F) * b ^ 4 * d * x + -((5670 : F) * b ^ 4 * d * t) + -((2162025 : F) * b ^ 4 * d) + (450 : F) * b ^ 4 * f ^ 2 + -((21600 : F) * b ^ 4 * f * x) + (32715 : F) * b ^ 4 * f + (194400 : F) * b ^ 4 * x ^ 2)) +
  ((-((2149200 : F) * b ^ 4 * x) + (23895 : F) * b ^ 4 * t + (810 : F) * b ^ 4 * c + -((10530 : F) * b ^ 4 * s) + (1662165 : F) * b ^ 4 + -((3240 : F) * b ^ 3 * d ^ 2 * g) + (9180 : F) * b ^ 3 * d * g + (3240 : F) * b ^ 3 * d * r) +
  (-((1260 : F) * b ^ 3 * f * g) + -((16200 : F) * b ^ 3 * g * x) + (1080 : F) * b ^ 3 * g * t + (6120 : F) * b ^ 3 * g + -((14580 : F) * b ^ 3 * r) + -((30375 : F) * b ^ 2 * d ^ 4) + -((1620 : F) * b ^ 2 * d ^ 3 * f) + -((51840 : F) * b ^ 2 * d ^ 3 * x)))) +
  ((((581580 : F) * b ^ 2 * d ^ 3 + -((46980 : F) * b ^ 2 * d ^ 2 * f) + (1205280 : F) * b ^ 2 * d ^ 2 * x + -((36450 : F) * b ^ 2 * d ^ 2 * t) + (4860 : F) * b ^ 2 * d ^ 2 * s + -((1287333 : F) * b ^ 2 * d ^ 2) + (810 : F) * b ^ 2 * d * f ^ 2 + -((110160 : F) * b ^ 2 * d * f * x)) +
  ((3240 : F) * b ^ 2 * d * f * t + (90720 : F) * b ^ 2 * d * f + (540 : F) * b ^ 2 * d * g ^ 2 + (486000 : F) * b ^ 2 * d * x ^ 2 + -((1419120 : F) * b ^ 2 * d * x) + (75330 : F) * b ^ 2 * d * t + (2430 : F) * b ^ 2 * d * c + -((48600 : F) * b ^ 2 * d * s))) +
  (((1096254 : F) * b ^ 2 * d + -((30 : F) * b ^ 2 * f ^ 3) + (1620 : F) * b ^ 2 * f ^ 2 * x + (3465 : F) * b ^ 2 * f ^ 2 + -((32400 : F) * b ^ 2 * f * x ^ 2) + (127440 : F) * b ^ 2 * f * x + -((12150 : F) * b ^ 2 * f * t) + (810 : F) * b ^ 2 * f * s) +
  ((-((126288 : F) * b ^ 2 * f) + -((1620 : F) * b ^ 2 * g ^ 2) + -((97200 : F) * b ^ 2 * x ^ 2) + (6480 : F) * b ^ 2 * x * c + -((38880 : F) * b ^ 2 * x * s) + -((98280 : F) * b ^ 2 * x) + (1215 : F) * b ^ 2 * t ^ 2 + -((4860 : F) * b ^ 2 * t)) + (-((15390 : F) * b ^ 2 * c) + (44550 : F) * b ^ 2 * s + -((2373 : F) * b ^ 2) + -((3240 : F) * b * d ^ 3 * g) + (756 : F) * b * d ^ 2 * f * g + (3240 : F) * b * d ^ 2 * g * x + (5400 : F) * b * d ^ 2 * g + (9720 : F) * b * d ^ 2 * r))))) +
  ((((-((2268 : F) * b * d * f * g) + -((9720 : F) * b * d * g * x) + (6480 : F) * b * d * g * t + (10044 : F) * b * d * g + (9720 : F) * b * d * x * r + -((16200 : F) * b * d * r) + (144 : F) * b * f ^ 2 * g + -((324 : F) * b * f * g * t)) +
  (-((2124 : F) * b * f * g) + -((18 : F) * b * g ^ 3) + (3240 : F) * b * g * x * t + -((2160 : F) * b * g * x) + -((5400 : F) * b * g * t) + (2196 : F) * b * g + -((9720 : F) * b * x * r) + -((324 : F) * b * s * r))) +
  ((-((972 : F) * b * r) + (81 : F) * d ^ 6 + -((4617 : F) * d ^ 5) + (459 : F) * d ^ 4 * f + (567 : F) * d ^ 4 * t + (4320 : F) * d ^ 4 + -((9 : F) * d ^ 3 * f ^ 2) + (5256 : F) * d ^ 3 * f) +
  ((-((9882 : F) * d ^ 3 * t) + (324 : F) * d ^ 3 * c + (2592 : F) * d ^ 3 * s + -((15453 : F) * d ^ 3) + -((729 : F) * d ^ 2 * f ^ 2) + (2754 : F) * d ^ 2 * f * t + -((162 : F) * d ^ 2 * f * s) + -((15471 : F) * d ^ 2 * f)) + ((378 : F) * d ^ 2 * g ^ 2 + -((243 : F) * d ^ 2 * t ^ 2) + (3807 : F) * d ^ 2 * t + -((1458 : F) * d ^ 2 * c) + -((5184 : F) * d ^ 2 * s) + (97443 : F) * d ^ 2 + (9 : F) * d * f ^ 3 + -((135 : F) * d * f ^ 2 * t))))) +
  ((((3024 : F) * d * f ^ 2 + -((45 : F) * d * f * g ^ 2) + -((3942 : F) * d * f * t) + (486 : F) * d * f * c + -((486 : F) * d * f * s) + -((15984 : F) * d * f) + -((414 : F) * d * g ^ 2) + (729 : F) * d * t ^ 2) +
  ((1890 : F) * d * t + -((5508 : F) * d * c) + -((243 : F) * d * s ^ 2) + (10044 : F) * d * s + -((11997 : F) * d) + f ^ 4 + -((136 : F) * f ^ 3) + (324 : F) * f ^ 2 * t)) +
  ((-((27 : F) * f ^ 2 * c) + (81 : F) * f ^ 2 * s + (654 : F) * f ^ 2 + (27 : F) * f * g ^ 2 + -((54 : F) * f * g * r) + -((243 : F) * f * t ^ 2) + -((162 : F) * f * t * s) + (486 : F) * f * c) +
  ((-((864 : F) * f * s) + (1067 : F) * f + -((162 : F) * g ^ 2 * t) + -((27 : F) * g ^ 2 * s) + (54 : F) * g ^ 2 + -((81 : F) * t ^ 3) + (162 : F) * t ^ 2 + (81 : F) * t) + ((81 : F) * c ^ 2 + -((324 : F) * c * s) + (432 : F) * c + (243 : F) * s ^ 2 + -((594 : F) * s) + -((162 : F) * r ^ 2) + (358 : F)))))))

def scaledR_9 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((2106 : F) * b ^ 7 + (5022 : F) * b ^ 5 * d ^ 2 + -((68526 : F) * b ^ 5 * d) + (4104 : F) * b ^ 5 * f + (210600 : F) * b ^ 5 * x + -((1782 : F) * b ^ 5 * t) + -((55134 : F) * b ^ 5) + -((2970 : F) * b ^ 4 * d * g)) +
  (((12825 : F) * b ^ 4 * g + (810 : F) * b ^ 4 * r + (42120 : F) * b ^ 3 * d ^ 3 + -((4860 : F) * b ^ 3 * d ^ 2 * f) + -((97200 : F) * b ^ 3 * d ^ 2 * x) + (22680 : F) * b ^ 3 * d ^ 2 + (56160 : F) * b ^ 3 * d * f + (972000 : F) * b ^ 3 * d * x) +
  (-((32400 : F) * b ^ 3 * d * t) + (3240 : F) * b ^ 3 * d * s + -((581040 : F) * b ^ 3 * d) + -((1305 : F) * b ^ 3 * f ^ 2) + -((16200 : F) * b ^ 3 * f * x) + (1080 : F) * b ^ 3 * f * t + -((31410 : F) * b ^ 3 * f) + (180 : F) * b ^ 3 * g ^ 2))) +
  (((486000 : F) * b ^ 3 * x ^ 2 + -((891000 : F) * b ^ 3 * x) + (32940 : F) * b ^ 3 * t + -((14580 : F) * b ^ 3 * s) + (223470 : F) * b ^ 3 + -((15390 : F) * b ^ 2 * d ^ 2 * g) + (1080 : F) * b ^ 2 * d * f * g + (30510 : F) * b ^ 2 * d * g) +
  (((2430 : F) * b ^ 2 * d * r + -((4050 : F) * b ^ 2 * f * g) + (810 : F) * b ^ 2 * g * t + -((1296 : F) * b ^ 2 * g) + (9720 : F) * b ^ 2 * x * r + -((15390 : F) * b ^ 2 * r) + -((2592 : F) * b * d ^ 5) + (12960 : F) * b * d ^ 4) +
  (-((7560 : F) * b * d ^ 3 * f) + -((51840 : F) * b * d ^ 3 * x) + (3240 : F) * b * d ^ 3 * t + -((2160 : F) * b * d ^ 3) + (405 : F) * b * d ^ 2 * f ^ 2 + (3240 : F) * b * d ^ 2 * f * x + (42120 : F) * b * d ^ 2 * f + (103680 : F) * b * d ^ 2 * x)))) +
  (((-((34020 : F) * b * d ^ 2 * t) + (9720 : F) * b * d ^ 2 * s + -((190026 : F) * b * d ^ 2) + -((4455 : F) * b * d * f ^ 2) + (9720 : F) * b * d * f * x + (6480 : F) * b * d * f * t + -((972 : F) * b * d * f) + (1080 : F) * b * d * g ^ 2) +
  (((9720 : F) * b * d * x * s + -((200880 : F) * b * d * x) + (11340 : F) * b * d * t + -((16200 : F) * b * d * s) + (20898 : F) * b * d + (90 : F) * b * f ^ 3 + -((1620 : F) * b * f ^ 2 * x) + -((135 : F) * b * f ^ 2 * t)) +
  ((1620 : F) * b * f ^ 2 + -((45 : F) * b * f * g ^ 2) + (3240 : F) * b * f * x * t + (17280 : F) * b * f * x + -((5400 : F) * b * f * t) + -((756 : F) * b * f) + (540 : F) * b * g ^ 2 * x + -((900 : F) * b * g ^ 2)))) +
  ((((6480 : F) * b * x * c + -((9720 : F) * b * x * s) + (11880 : F) * b * x + (2862 : F) * b * t + -((243 : F) * b * s ^ 2) + -((972 : F) * b * s) + (2934 : F) * b + (189 : F) * d ^ 4 * g) +
  (-((3294 : F) * d ^ 3 * g) + (324 : F) * d ^ 3 * r + (918 : F) * d ^ 2 * f * g + -((162 : F) * d ^ 2 * g * t) + (1269 : F) * d ^ 2 * g + -((1458 : F) * d ^ 2 * r) + -((45 : F) * d * f ^ 2 * g) + -((1314 : F) * d * f * g))) +
  (((486 : F) * d * f * r + (486 : F) * d * g * t + (630 : F) * d * g + -((5508 : F) * d * r) + (108 : F) * f ^ 2 * g + -((27 : F) * f ^ 2 * r) + -((162 : F) * f * g * t) + -((54 : F) * f * g * s)) +
  ((486 : F) * f * r + -((18 : F) * g ^ 3) + -((81 : F) * g * t ^ 2) + (108 : F) * g * t + (27 : F) * g + (162 : F) * c * r + -((324 : F) * s * r) + (432 : F) * r)))))

def scaledR_10 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((2268 : F) * b ^ 6 * d + -((67230 : F) * b ^ 6) + -((594 : F) * b ^ 5 * g) + (98010 : F) * b ^ 4 * d ^ 2 + -((2970 : F) * b ^ 4 * d * f) + -((64800 : F) * b ^ 4 * d * x) + -((513810 : F) * b ^ 4 * d) + (24705 : F) * b ^ 4 * f) +
  ((291600 : F) * b ^ 4 * x + -((8910 : F) * b ^ 4 * t) + (810 : F) * b ^ 4 * s + (124740 : F) * b ^ 4 + -((11880 : F) * b ^ 3 * d * g) + (360 : F) * b ^ 3 * f * g + (15840 : F) * b ^ 3 * g + -((9720 : F) * b ^ 2 * d ^ 4))) +
  (((162000 : F) * b ^ 2 * d ^ 3 + -((21870 : F) * b ^ 2 * d ^ 2 * f) + -((194400 : F) * b ^ 2 * d ^ 2 * x) + (4860 : F) * b ^ 2 * d ^ 2 * t + -((464130 : F) * b ^ 2 * d ^ 2) + (540 : F) * b ^ 2 * d * f ^ 2 + (88830 : F) * b ^ 2 * d * f + -((97200 : F) * b ^ 2 * d * x ^ 2)) +
  (((324000 : F) * b ^ 2 * d * x + -((43740 : F) * b ^ 2 * d * t) + (2430 : F) * b ^ 2 * d * s + -((6750 : F) * b ^ 2 * d) + -((2565 : F) * b ^ 2 * f ^ 2) + (810 : F) * b ^ 2 * f * t + -((19656 : F) * b ^ 2 * f) + (135 : F) * b ^ 2 * g ^ 2) +
  ((194400 : F) * b ^ 2 * x ^ 2 + (9720 : F) * b ^ 2 * x * s + (19440 : F) * b ^ 2 * x + (13770 : F) * b ^ 2 * t + -((15390 : F) * b ^ 2 * s) + (35100 : F) * b ^ 2 + (1080 : F) * b * d ^ 3 * g + -((14580 : F) * b * d ^ 2 * g))))) +
  ((((2160 : F) * b * d * f * g + (9180 : F) * b * d * g + -((45 : F) * b * f ^ 2 * g) + (1080 : F) * b * f * g * x + -((1800 : F) * b * f * g) + (1278 : F) * b * g + (9720 : F) * b * x * r + -((2592 : F) * d ^ 5)) +
  (((189 : F) * d ^ 4 * f + (34560 : F) * d ^ 4 + -((7614 : F) * d ^ 3 * f) + (3240 : F) * d ^ 3 * t + (324 : F) * d ^ 3 * s + -((46008 : F) * d ^ 3) + (567 : F) * d ^ 2 * f ^ 2 + -((162 : F) * d ^ 2 * f * t)) +
  ((12069 : F) * d ^ 2 * f + -((27 : F) * d ^ 2 * g ^ 2) + -((8100 : F) * d ^ 2 * t) + -((1458 : F) * d ^ 2 * s) + -((13122 : F) * d ^ 2) + -((15 : F) * d * f ^ 3) + -((981 : F) * d * f ^ 2) + (486 : F) * d * f * t))) +
  (((486 : F) * d * f * s + (1926 : F) * d * f + (81 : F) * d * g ^ 2 + -((972 : F) * d * t) + -((5508 : F) * d * s) + (3930 : F) * d + (24 : F) * f ^ 3 + (27 : F) * f ^ 2 * t) +
  ((-((27 : F) * f ^ 2 * s) + -((72 : F) * f ^ 2) + -((18 : F) * f * g ^ 2) + -((81 : F) * f * t ^ 2) + (108 : F) * f * t + (486 : F) * f * s + -((333 : F) * f) + -((27 : F) * g ^ 2 * t)) +
  ((18 : F) * g ^ 2 + (270 : F) * t + (162 : F) * c * s + -((243 : F) * s ^ 2) + (432 : F) * s + (81 : F) * r ^ 2 + -((186 : F)))))))

def scaledR_11 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((324 : F) * b ^ 7 + (62208 : F) * b ^ 5 * d + -((594 : F) * b ^ 5 * f) + -((16200 : F) * b ^ 5 * x) + -((195588 : F) * b ^ 5) + -((2970 : F) * b ^ 4 * g) + -((16200 : F) * b ^ 3 * d ^ 3) + (293220 : F) * b ^ 3 * d ^ 2) +
  (-((15120 : F) * b ^ 3 * d * f) + -((48600 : F) * b ^ 3 * d * x) + (3240 : F) * b ^ 3 * d * t + -((524340 : F) * b ^ 3 * d) + (180 : F) * b ^ 3 * f ^ 2 + (30420 : F) * b ^ 3 * f + -((97200 : F) * b ^ 3 * x ^ 2) + (307800 : F) * b ^ 3 * x)) +
  ((-((14580 : F) * b ^ 3 * t) + (1800 : F) * b ^ 3 + (1620 : F) * b ^ 2 * d ^ 2 * g + -((14580 : F) * b ^ 2 * d * g) + (270 : F) * b ^ 2 * f * g + (4590 : F) * b ^ 2 * g + -((19440 : F) * b * d ^ 4) + (1080 : F) * b * d ^ 3 * f) +
  (-((6480 : F) * b * d ^ 3 * x) + (164160 : F) * b * d ^ 3 + -((24300 : F) * b * d ^ 2 * f) + (29160 : F) * b * d ^ 2 * x + (9720 : F) * b * d ^ 2 * t + -((160380 : F) * b * d ^ 2) + (1080 : F) * b * d * f ^ 2 + -((9720 : F) * b * d * f * x)))) +
  ((((25380 : F) * b * d * f + (110160 : F) * b * d * x + -((16200 : F) * b * d * t) + -((29700 : F) * b * d) + -((15 : F) * b * f ^ 3) + (540 : F) * b * f ^ 2 * x + -((900 : F) * b * f ^ 2) + -((9720 : F) * b * f * x)) +
  ((2250 : F) * b * f + -((3240 : F) * b * x * c) + (9720 : F) * b * x * s + -((8640 : F) * b * x) + -((972 : F) * b * t) + (4740 : F) * b + (1080 : F) * d ^ 3 * g + -((54 : F) * d ^ 2 * f * g))) +
  ((-((2700 : F) * d ^ 2 * g) + (162 : F) * d * f * g + -((324 : F) * d * g) + (9 : F) * f ^ 2 * g + -((54 : F) * f * g * t) + (36 : F) * f * g + -((3 : F) * g ^ 3) + (90 : F) * g) +
  ((162 : F) * s * r))))

def scaledQuot_0 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_0 b d f g x t u c s r +
  scaledS_0 b d f g x t u c s r

def scaledQuot_1 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_1 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_0 b d f g x t u c s r +
  scaledS_1 b d f g x t u c s r

def scaledQuot_2 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_2 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_1 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_0 b d f g x t u c s r +
  scaledS_2 b d f g x t u c s r

def scaledQuot_3 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_3 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_2 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_1 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_0 b d f g x t u c s r +
  scaledS_3 b d f g x t u c s r

def scaledQuot_4 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_4 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_3 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_2 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_1 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_0 b d f g x t u c s r +
  scaledS_4 b d f g x t u c s r

def scaledQuot_5 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_5 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_4 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_3 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_2 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_1 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_0 b d f g x t u c s r +
  scaledS_5 b d f g x t u c s r

def scaledQuot_6 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_6 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_5 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_4 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_3 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_2 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_1 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_0 b d f g x t u c s r +
  scaledS_6 b d f g x t u c s r

def scaledQuot_7 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_7 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_6 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_5 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_4 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_3 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_2 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_1 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_0 b d f g x t u c s r +
  scaledS_7 b d f g x t u c s r

def scaledQuot_8 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_8 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_7 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_6 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_5 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_4 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_3 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_2 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_1 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_0 b d f g x t u c s r

def scaledQuot_9 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_9 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_8 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_7 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_6 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_5 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_4 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_3 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_2 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_1 b d f g x t u c s r

def scaledQuot_10 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_10 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_9 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_8 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_7 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_6 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_5 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_4 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_3 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_2 b d f g x t u c s r

def scaledQuot_11 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_11 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_10 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_9 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_8 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_7 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_6 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_5 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_4 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_3 b d f g x t u c s r

def scaledQuot_12 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_0 b d f g x t u c s r * scaledLast_12 b d f g x t u c s r +
  scaledOctic_1 b d f g x t u c s r * scaledLast_11 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_10 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_9 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_8 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_7 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_6 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_5 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_4 b d f g x t u c s r

def scaledQuot_13 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_1 b d f g x t u c s r * scaledLast_12 b d f g x t u c s r +
  scaledOctic_2 b d f g x t u c s r * scaledLast_11 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_10 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_9 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_8 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_7 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_6 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_5 b d f g x t u c s r

def scaledQuot_14 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_2 b d f g x t u c s r * scaledLast_12 b d f g x t u c s r +
  scaledOctic_3 b d f g x t u c s r * scaledLast_11 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_10 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_9 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_8 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_7 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_6 b d f g x t u c s r

def scaledQuot_15 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_3 b d f g x t u c s r * scaledLast_12 b d f g x t u c s r +
  scaledOctic_4 b d f g x t u c s r * scaledLast_11 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_10 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_9 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_8 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_7 b d f g x t u c s r

def scaledQuot_16 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_4 b d f g x t u c s r * scaledLast_12 b d f g x t u c s r +
  scaledOctic_5 b d f g x t u c s r * scaledLast_11 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_10 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_9 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_8 b d f g x t u c s r

def scaledQuot_17 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_5 b d f g x t u c s r * scaledLast_12 b d f g x t u c s r +
  scaledOctic_6 b d f g x t u c s r * scaledLast_11 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_10 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_9 b d f g x t u c s r

def scaledQuot_18 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_6 b d f g x t u c s r * scaledLast_12 b d f g x t u c s r +
  scaledOctic_7 b d f g x t u c s r * scaledLast_11 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_10 b d f g x t u c s r

def scaledQuot_19 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_7 b d f g x t u c s r * scaledLast_12 b d f g x t u c s r +
  scaledOctic_8 b d f g x t u c s r * scaledLast_11 b d f g x t u c s r

def scaledQuot_20 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  scaledOctic_8 b d f g x t u c s r * scaledLast_12 b d f g x t u c s r

def scaledQuotVal_0 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((4806 : F) * b ^ 6 + -((4590 : F) * b ^ 4 * d ^ 2) + (58185 : F) * b ^ 4 * d + -((1260 : F) * b ^ 4 * f) + (270 : F) * b ^ 4 * t + -((85815 : F) * b ^ 4) + (360 : F) * b ^ 3 * d * g + -((1620 : F) * b ^ 3 * g)) +
  ((-((14580 : F) * b ^ 2 * d ^ 3) + (540 : F) * b ^ 2 * d ^ 2 * f + (85050 : F) * b ^ 2 * d ^ 2 + -((5670 : F) * b ^ 2 * d * f) + (3240 : F) * b ^ 2 * d * t + -((88776 : F) * b ^ 2 * d) + (45 : F) * b ^ 2 * f ^ 2 + (6660 : F) * b ^ 2 * f) +
  (-((32400 : F) * b ^ 2 * x ^ 2) + -((2700 : F) * b ^ 2 * t) + (810 : F) * b ^ 2 * c + -((3276 : F) * b ^ 2) + (1080 : F) * b * d ^ 2 * g + -((1800 : F) * b * d * g) + -((108 : F) * b * g) + -((1080 : F) * b * x * r)))) +
  (((-((27 : F) * d ^ 5) + -((1755 : F) * d ^ 4) + (252 : F) * d ^ 3 * f + -((135 : F) * d ^ 3 * t) + (5715 : F) * d ^ 3 + -((9 : F) * d ^ 2 * f ^ 2) + -((414 : F) * d ^ 2 * f) + (1215 : F) * d ^ 2 * t) +
  (-((81 : F) * d ^ 2 * c) + -((9945 : F) * d ^ 2) + -((54 : F) * d * f ^ 2) + (1728 : F) * d * f + (81 : F) * d * t ^ 2 + -((135 : F) * d * t) + (648 : F) * d * c + (1215 : F) * d)) +
  (((4 : F) * f ^ 3 + -((9 : F) * f ^ 2 * t) + -((75 : F) * f ^ 2) + -((3 : F) * f * g ^ 2) + -((54 : F) * f * c) + -((114 : F) * f) + (81 : F) * t ^ 2 + (54 : F) * t * c) +
  (-((99 : F) * t) + -((81 : F) * c) + (27 : F) * s ^ 2 + -((31 : F))))))

def scaledQuotVal_1 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((-((1944 : F) * b ^ 5 * d) + (23949 : F) * b ^ 5 + (90 : F) * b ^ 4 * g + -((20385 : F) * b ^ 3 * d ^ 2) + (360 : F) * b ^ 3 * d * f + (82800 : F) * b ^ 3 * d + -((4050 : F) * b ^ 3 * f) + (2430 : F) * b ^ 3 * t) +
  ((-((25137 : F) * b ^ 3) + (1080 : F) * b ^ 2 * d * g + -((900 : F) * b ^ 2 * g) + (810 : F) * b ^ 2 * r + (621 : F) * b * d ^ 4 + -((15201 : F) * b * d ^ 3) + (1323 : F) * b * d ^ 2 * f + -((1053 : F) * b * d ^ 2 * t)) +
  ((30456 : F) * b * d ^ 2 + -((3744 : F) * b * d * f) + (3564 : F) * b * d * t + -((270 : F) * b * d * c) + (477 : F) * b * d + (81 : F) * b * f ^ 2 + -((162 : F) * b * f * t) + (135 : F) * b * f))) +
  ((-((1080 : F) * b * x * s) + (81 : F) * b * t ^ 2 + (2187 : F) * b * t + (810 : F) * b * c + -((1836 : F) * b) + -((45 : F) * d ^ 3 * g) + (405 : F) * d ^ 2 * g + -((81 : F) * d ^ 2 * r)) +
  (((54 : F) * d * g * t + -((45 : F) * d * g) + (648 : F) * d * r + -((3 : F) * f ^ 2 * g) + -((54 : F) * f * r) + (54 : F) * g * t + (18 : F) * g * c + -((33 : F) * g)) +
  ((54 : F) * t * r + -((81 : F) * r)))))

def scaledQuotVal_2 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((-((324 : F) * b ^ 6) + -((16470 : F) * b ^ 4 * d) + (90 : F) * b ^ 4 * f + (55935 : F) * b ^ 4 + (810 : F) * b ^ 3 * g + (3105 : F) * b ^ 2 * d ^ 3 + -((36450 : F) * b ^ 2 * d ^ 2) + (1890 : F) * b ^ 2 * d * f) +
  ((-((1215 : F) * b ^ 2 * d * t) + (65475 : F) * b ^ 2 * d + -((5760 : F) * b ^ 2 * f) + (10800 : F) * b ^ 2 * x ^ 2 + (4455 : F) * b ^ 2 * t + -((135 : F) * b ^ 2 * c) + (810 : F) * b ^ 2 * s + (13644 : F) * b ^ 2) +
  (-((351 : F) * b * d ^ 2 * g) + (1188 : F) * b * d * g + -((270 : F) * b * d * r) + -((54 : F) * b * f * g) + (54 : F) * b * g * t + (729 : F) * b * g + (810 : F) * b * r + (621 : F) * d ^ 4))) +
  (((-((45 : F) * d ^ 3 * f) + -((5841 : F) * d ^ 3) + (648 : F) * d ^ 2 * f + -((1053 : F) * d ^ 2 * t) + -((81 : F) * d ^ 2 * s) + (12204 : F) * d ^ 2 + (54 : F) * d * f * t + -((1989 : F) * d * f)) +
  ((9 : F) * d * g ^ 2 + (1404 : F) * d * t + -((270 : F) * d * c) + (648 : F) * d * s + -((2331 : F) * d) + -(f ^ 3) + (81 : F) * f ^ 2 + -((108 : F) * f * t))) +
  (((18 : F) * f * c + -((54 : F) * f * s) + (210 : F) * f + (9 : F) * g ^ 2 + (18 : F) * g * r + (81 : F) * t ^ 2 + (54 : F) * t * s + (27 : F) * t) +
  ((90 : F) * c + -((81 : F) * s) + (88 : F)))))

def scaledQuotVal_3 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((-((5319 : F) * b ^ 5) + (4185 : F) * b ^ 3 * d ^ 2 + -((44145 : F) * b ^ 3 * d) + (1215 : F) * b ^ 3 * f + -((16200 : F) * b ^ 3 * x) + -((405 : F) * b ^ 3 * t) + (51300 : F) * b ^ 3 + -((405 : F) * b ^ 2 * d * g)) +
  ((1485 : F) * b ^ 2 * g + -((135 : F) * b ^ 2 * r) + (6210 : F) * b * d ^ 3 + -((351 : F) * b * d ^ 2 * f) + (1620 : F) * b * d ^ 2 * x + -((28890 : F) * b * d ^ 2) + (2808 : F) * b * d * f + -((12960 : F) * b * d * x))) +
  ((-((2430 : F) * b * d * t) + -((270 : F) * b * d * s) + (21006 : F) * b * d + -((54 : F) * b * f ^ 2) + (1080 : F) * b * f * x + (54 : F) * b * f * t + -((1971 : F) * b * f) + (9 : F) * b * g ^ 2) +
  ((-((1080 : F) * b * x * t) + (1620 : F) * b * x + (1890 : F) * b * t + -((270 : F) * b * c) + (810 : F) * b * s + (810 : F) * b + -((351 : F) * d ^ 2 * g) + (18 : F) * d * f * g) +
  ((468 : F) * d * g + -((270 : F) * d * r) + -((36 : F) * f * g) + (18 : F) * f * r + (54 : F) * g * t + (18 : F) * g * s + (9 : F) * g + (90 : F) * r))))

def scaledQuotVal_4 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((2295 : F) * b ^ 4 * d + -((13365 : F) * b ^ 4) + -((135 : F) * b ^ 3 * g) + (11340 : F) * b ^ 2 * d ^ 2 + -((405 : F) * b ^ 2 * d * f) + (5400 : F) * b ^ 2 * d * x + -((39285 : F) * b ^ 2 * d) + (1890 : F) * b ^ 2 * f) +
  (-((16200 : F) * b ^ 2 * x) + -((405 : F) * b ^ 2 * t) + -((135 : F) * b ^ 2 * s) + (11583 : F) * b ^ 2 + -((810 : F) * b * d * g) + (18 : F) * b * f * g + -((360 : F) * b * g * x) + (630 : F) * b * g)) +
  ((-((270 : F) * b * r) + (27 : F) * d ^ 4 + (1998 : F) * d ^ 3 + -((270 : F) * d ^ 2 * f) + (81 : F) * d ^ 2 * t + -((4833 : F) * d ^ 2) + (9 : F) * d * f ^ 2 + (630 : F) * d * f) +
  ((-((243 : F) * d * t) + (54 : F) * d * c + -((270 : F) * d * s) + (2034 : F) * d + -((18 : F) * f ^ 2) + (18 : F) * f * s + -((180 : F) * f) + (9 : F) * g ^ 2) +
  ((27 : F) * t ^ 2 + -((54 : F) * t) + -((81 : F) * c) + (90 : F) * s + -((99 : F))))))

def scaledQuotVal_5 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((459 : F) * b ^ 5 + (6480 : F) * b ^ 3 * d + -((135 : F) * b ^ 3 * f) + (2700 : F) * b ^ 3 * x + -((15525 : F) * b ^ 3) + -((135 : F) * b ^ 2 * g) + -((378 : F) * b * d ^ 3) + (8181 : F) * b * d ^ 2) +
  (-((702 : F) * b * d * f) + (5400 : F) * b * d * x + (54 : F) * b * d * t + -((9909 : F) * b * d) + (9 : F) * b * f ^ 2 + -((360 : F) * b * f * x) + (873 : F) * b * f + -((1800 : F) * b * x))) +
  ((-((81 : F) * b * t) + (54 : F) * b * c + -((270 : F) * b * s) + -((882 : F) * b) + (27 : F) * d ^ 2 * g + -((81 : F) * d * g) + (54 : F) * d * r + (18 : F) * g * t) +
  (-((18 : F) * g) + -((81 : F) * r))))

def scaledQuotVal_6 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((1620 : F) * b ^ 4 + -((783 : F) * b ^ 2 * d ^ 2) + (7209 : F) * b ^ 2 * d + -((162 : F) * b ^ 2 * f) + (5400 : F) * b ^ 2 * x + (27 : F) * b ^ 2 * t + -((6453 : F) * b ^ 2) + (18 : F) * b * d * g) +
  (-((27 : F) * b * g) + (54 : F) * b * r + -((378 : F) * d ^ 3) + (27 : F) * d ^ 2 * f + (891 : F) * d ^ 2 + (27 : F) * d * f + (54 : F) * d * t + (54 : F) * d * s)) +
  ((-((1539 : F) * d) + -((9 : F) * f ^ 2) + (18 : F) * f * t + (135 : F) * f + (3 : F) * g ^ 2 + (9 : F) * t + (54 : F) * c + -((81 : F) * s)) +
  ((90 : F))))

def scaledQuotVal_7 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((-((540 : F) * b ^ 3 * d) + (2700 : F) * b ^ 3 + (9 : F) * b ^ 2 * g + -((1566 : F) * b * d ^ 2) + (18 : F) * b * d * f + -((1080 : F) * b * d * x) + (2898 : F) * b * d + -((81 : F) * b * f)) +
  ((1620 : F) * b * x + (54 : F) * b * t + (54 : F) * b * s + (324 : F) * b + (18 : F) * d * g + (6 : F) * f * g + (3 : F) * g + (54 : F) * r))

def scaledQuotVal_8 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((-((135 : F) * b ^ 4) + -((810 : F) * b ^ 2 * d) + (9 : F) * b ^ 2 * f + -((1080 : F) * b ^ 2 * x) + (2745 : F) * b ^ 2 + (18 : F) * b * g + -((27 : F) * d ^ 3) + -((54 : F) * d ^ 2)) +
  (-((36 : F) * d * f) + -((27 : F) * d * t) + (873 : F) * d + (3 : F) * f ^ 2 + -((78 : F) * f) + -((27 : F) * c) + (54 : F) * s + -((60 : F))))

def scaledQuotVal_9 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((-((405 : F) * b ^ 3) + (135 : F) * b * d ^ 2 + -((675 : F) * b * d) + (45 : F) * b * f + -((1080 : F) * b * x) + -((27 : F) * b * t) + -((45 : F) * b) + -((9 : F) * d * g)) +
  (-((27 : F) * r)))

def scaledQuotVal_10 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((162 : F) * b ^ 2 * d + -((783 : F) * b ^ 2) + -((9 : F) * b * g) + (135 : F) * d ^ 2 + -((9 : F) * d * f) + -((315 : F) * d) + (27 : F) * f + -((27 : F) * t)) +
  (-((27 : F) * s) + (27 : F)))

def scaledQuotVal_11 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (54 : F) * b ^ 3 + (324 : F) * b * d + -((9 : F) * b * f) + (540 : F) * b * x + -((396 : F) * b) + -((9 : F) * g)

def scaledQuotVal_12 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((243 : F) * b ^ 2) + (27 : F) * d ^ 2 + -((189 : F) * d) + (18 : F) * f + -((27 : F) * t) + (9 : F)

def scaledQuotVal_13 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (108 : F) * b * d + -((270 : F) * b) + -((9 : F) * g)

def scaledQuotVal_14 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (54 : F) * b ^ 2 + (108 : F) * d + -((9 : F) * f) + -((18 : F))

def scaledQuotVal_15 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (108 : F) * b

def scaledQuotVal_16 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((27 : F) * d) + (27 : F)

def scaledQuotVal_17 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((27 : F) * b)

def scaledQuotVal_18 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((27 : F))

def scaledQuotVal_19 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (0 : F)

def scaledQuotVal_20 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (27 : F)

lemma scaledQuot_0_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_0 b d f g x t u c s r = scaledQuotVal_0 b d f g x t u c s r := by
  unfold scaledQuot_0 scaledQuotVal_0 scaledOctic_0 scaledLast_0 scaledS_0
  ring

lemma scaledQuot_1_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_1 b d f g x t u c s r = scaledQuotVal_1 b d f g x t u c s r := by
  unfold scaledQuot_1 scaledQuotVal_1 scaledOctic_0 scaledOctic_1 scaledLast_1 scaledLast_0 scaledS_1
  ring

lemma scaledQuot_2_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_2 b d f g x t u c s r = scaledQuotVal_2 b d f g x t u c s r := by
  unfold scaledQuot_2 scaledQuotVal_2 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledLast_2 scaledLast_1 scaledLast_0 scaledS_2
  ring

lemma scaledQuot_3_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_3 b d f g x t u c s r = scaledQuotVal_3 b d f g x t u c s r := by
  unfold scaledQuot_3 scaledQuotVal_3 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledLast_3 scaledLast_2 scaledLast_1 scaledLast_0 scaledS_3
  ring

lemma scaledQuot_4_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_4 b d f g x t u c s r = scaledQuotVal_4 b d f g x t u c s r := by
  unfold scaledQuot_4 scaledQuotVal_4 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledLast_4 scaledLast_3 scaledLast_2 scaledLast_1 scaledLast_0 scaledS_4
  ring

lemma scaledQuot_5_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_5 b d f g x t u c s r = scaledQuotVal_5 b d f g x t u c s r := by
  unfold scaledQuot_5 scaledQuotVal_5 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledLast_5 scaledLast_4 scaledLast_3 scaledLast_2 scaledLast_1 scaledLast_0 scaledS_5
  ring

lemma scaledQuot_6_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_6 b d f g x t u c s r = scaledQuotVal_6 b d f g x t u c s r := by
  unfold scaledQuot_6 scaledQuotVal_6 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledLast_6 scaledLast_5 scaledLast_4 scaledLast_3 scaledLast_2 scaledLast_1 scaledLast_0 scaledS_6
  ring

lemma scaledQuot_7_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_7 b d f g x t u c s r = scaledQuotVal_7 b d f g x t u c s r := by
  unfold scaledQuot_7 scaledQuotVal_7 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledLast_7 scaledLast_6 scaledLast_5 scaledLast_4 scaledLast_3 scaledLast_2 scaledLast_1 scaledLast_0 scaledS_7
  ring

lemma scaledQuot_8_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_8 b d f g x t u c s r = scaledQuotVal_8 b d f g x t u c s r := by
  unfold scaledQuot_8 scaledQuotVal_8 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_8 scaledLast_7 scaledLast_6 scaledLast_5 scaledLast_4 scaledLast_3 scaledLast_2 scaledLast_1 scaledLast_0
  ring

lemma scaledQuot_9_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_9 b d f g x t u c s r = scaledQuotVal_9 b d f g x t u c s r := by
  unfold scaledQuot_9 scaledQuotVal_9 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_9 scaledLast_8 scaledLast_7 scaledLast_6 scaledLast_5 scaledLast_4 scaledLast_3 scaledLast_2 scaledLast_1
  ring

lemma scaledQuot_10_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_10 b d f g x t u c s r = scaledQuotVal_10 b d f g x t u c s r := by
  unfold scaledQuot_10 scaledQuotVal_10 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_10 scaledLast_9 scaledLast_8 scaledLast_7 scaledLast_6 scaledLast_5 scaledLast_4 scaledLast_3 scaledLast_2
  ring

lemma scaledQuot_11_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_11 b d f g x t u c s r = scaledQuotVal_11 b d f g x t u c s r := by
  unfold scaledQuot_11 scaledQuotVal_11 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_11 scaledLast_10 scaledLast_9 scaledLast_8 scaledLast_7 scaledLast_6 scaledLast_5 scaledLast_4 scaledLast_3
  ring

lemma scaledQuot_12_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_12 b d f g x t u c s r = scaledQuotVal_12 b d f g x t u c s r := by
  unfold scaledQuot_12 scaledQuotVal_12 scaledOctic_0 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_12 scaledLast_11 scaledLast_10 scaledLast_9 scaledLast_8 scaledLast_7 scaledLast_6 scaledLast_5 scaledLast_4
  ring

lemma scaledQuot_13_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_13 b d f g x t u c s r = scaledQuotVal_13 b d f g x t u c s r := by
  unfold scaledQuot_13 scaledQuotVal_13 scaledOctic_1 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_12 scaledLast_11 scaledLast_10 scaledLast_9 scaledLast_8 scaledLast_7 scaledLast_6 scaledLast_5
  ring

lemma scaledQuot_14_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_14 b d f g x t u c s r = scaledQuotVal_14 b d f g x t u c s r := by
  unfold scaledQuot_14 scaledQuotVal_14 scaledOctic_2 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_12 scaledLast_11 scaledLast_10 scaledLast_9 scaledLast_8 scaledLast_7 scaledLast_6
  ring

lemma scaledQuot_15_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_15 b d f g x t u c s r = scaledQuotVal_15 b d f g x t u c s r := by
  unfold scaledQuot_15 scaledQuotVal_15 scaledOctic_3 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_12 scaledLast_11 scaledLast_10 scaledLast_9 scaledLast_8 scaledLast_7
  ring

lemma scaledQuot_16_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_16 b d f g x t u c s r = scaledQuotVal_16 b d f g x t u c s r := by
  unfold scaledQuot_16 scaledQuotVal_16 scaledOctic_4 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_12 scaledLast_11 scaledLast_10 scaledLast_9 scaledLast_8
  ring

lemma scaledQuot_17_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_17 b d f g x t u c s r = scaledQuotVal_17 b d f g x t u c s r := by
  unfold scaledQuot_17 scaledQuotVal_17 scaledOctic_5 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_12 scaledLast_11 scaledLast_10 scaledLast_9
  ring

lemma scaledQuot_18_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_18 b d f g x t u c s r = scaledQuotVal_18 b d f g x t u c s r := by
  unfold scaledQuot_18 scaledQuotVal_18 scaledOctic_6 scaledOctic_7 scaledOctic_8 scaledLast_12 scaledLast_11 scaledLast_10
  ring

lemma scaledQuot_19_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_19 b d f g x t u c s r = scaledQuotVal_19 b d f g x t u c s r := by
  unfold scaledQuot_19 scaledQuotVal_19 scaledOctic_7 scaledOctic_8 scaledLast_12 scaledLast_11
  ring

lemma scaledQuot_20_eq {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledQuot_20 b d f g x t u c s r = scaledQuotVal_20 b d f g x t u c s r := by
  unfold scaledQuot_20 scaledQuotVal_20 scaledOctic_8 scaledLast_12
  ring

lemma prefix_div_coeff_0 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_0 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledQuotVal_0 scaledR_0
  ring

lemma prefix_div_coeff_1 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_1 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledQuotVal_1 scaledQuotVal_0 scaledR_1
  ring

lemma prefix_div_coeff_2 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_2 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_2
  ring

lemma prefix_div_coeff_3 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_3 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_3
  ring

lemma prefix_div_coeff_4 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_4 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_4
  ring

lemma prefix_div_coeff_5 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_5 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_5
  ring

lemma prefix_div_coeff_6 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_6 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_6
  ring

lemma prefix_div_coeff_7 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_7 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_7
  ring

lemma prefix_div_coeff_8 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_8 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_8
  ring

lemma prefix_div_coeff_9 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_9 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_9
  ring

lemma prefix_div_coeff_10 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_10 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_10
  ring

lemma prefix_div_coeff_11 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r +
    scaledR_11 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0 scaledR_11
  ring

lemma prefix_div_coeff_12 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1 scaledQuotVal_0
  ring

lemma prefix_div_coeff_13 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2 scaledQuotVal_1
  ring

lemma prefix_div_coeff_14 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3 scaledQuotVal_2
  ring

lemma prefix_div_coeff_15 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4 scaledQuotVal_3
  ring

lemma prefix_div_coeff_16 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5 scaledQuotVal_4
  ring

lemma prefix_div_coeff_17 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6 scaledQuotVal_5
  ring

lemma prefix_div_coeff_18 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7 scaledQuotVal_6
  ring

lemma prefix_div_coeff_19 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8 scaledQuotVal_7
  ring

lemma prefix_div_coeff_20 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_0 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_1 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_0 scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9 scaledQuotVal_8
  ring

lemma prefix_div_coeff_21 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_1 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_2 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_1 scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10 scaledQuotVal_9
  ring

lemma prefix_div_coeff_22 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_2 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_3 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_2 scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11 scaledQuotVal_10
  ring

lemma prefix_div_coeff_23 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_3 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_4 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_3 scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12 scaledQuotVal_11
  ring

lemma prefix_div_coeff_24 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_4 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_5 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_4 scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13 scaledQuotVal_12
  ring

lemma prefix_div_coeff_25 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_5 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_6 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_5 scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14 scaledQuotVal_13
  ring

lemma prefix_div_coeff_26 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_6 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_7 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_6 scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15 scaledQuotVal_14
  ring

lemma prefix_div_coeff_27 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_7 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_8 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_7 scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16 scaledQuotVal_15
  ring

lemma prefix_div_coeff_28 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_8 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_9 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_8 scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17 scaledQuotVal_16
  ring

lemma prefix_div_coeff_29 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_9 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_10 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_9 scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18 scaledQuotVal_17
  ring

lemma prefix_div_coeff_30 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_10 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_11 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_10 scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19 scaledQuotVal_18
  ring

lemma prefix_div_coeff_31 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_11 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r +
    scaledD_12 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r = (0 : F) := by
  unfold scaledD_11 scaledD_12 scaledQuotVal_20 scaledQuotVal_19
  ring

lemma prefix_div_coeff_32 {F : Type*} [CommRing F] (b d f g x t u c s r : F) :
    scaledD_12 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r = (81 : F) := by
  unfold scaledD_12 scaledQuotVal_20
  ring


def scaledPolyD {F : Type*} [CommRing F] (b d f g x t u c s r Z : F) : F :=
  scaledD_0 b d f g x t u c s r * Z ^ 0 +
  scaledD_1 b d f g x t u c s r * Z ^ 1 +
  scaledD_2 b d f g x t u c s r * Z ^ 2 +
  scaledD_3 b d f g x t u c s r * Z ^ 3 +
  scaledD_4 b d f g x t u c s r * Z ^ 4 +
  scaledD_5 b d f g x t u c s r * Z ^ 5 +
  scaledD_6 b d f g x t u c s r * Z ^ 6 +
  scaledD_7 b d f g x t u c s r * Z ^ 7 +
  scaledD_8 b d f g x t u c s r * Z ^ 8 +
  scaledD_9 b d f g x t u c s r * Z ^ 9 +
  scaledD_10 b d f g x t u c s r * Z ^ 10 +
  scaledD_11 b d f g x t u c s r * Z ^ 11 +
  scaledD_12 b d f g x t u c s r * Z ^ 12

def scaledPolyOctic {F : Type*} [CommRing F] (b d f g x t u c s r Z : F) : F :=
  scaledOctic_0 b d f g x t u c s r * Z ^ 0 +
  scaledOctic_1 b d f g x t u c s r * Z ^ 1 +
  scaledOctic_2 b d f g x t u c s r * Z ^ 2 +
  scaledOctic_3 b d f g x t u c s r * Z ^ 3 +
  scaledOctic_4 b d f g x t u c s r * Z ^ 4 +
  scaledOctic_5 b d f g x t u c s r * Z ^ 5 +
  scaledOctic_6 b d f g x t u c s r * Z ^ 6 +
  scaledOctic_7 b d f g x t u c s r * Z ^ 7 +
  scaledOctic_8 b d f g x t u c s r * Z ^ 8

def scaledPolyLast {F : Type*} [CommRing F] (b d f g x t u c s r Z : F) : F :=
  scaledLast_0 b d f g x t u c s r * Z ^ 0 +
  scaledLast_1 b d f g x t u c s r * Z ^ 1 +
  scaledLast_2 b d f g x t u c s r * Z ^ 2 +
  scaledLast_3 b d f g x t u c s r * Z ^ 3 +
  scaledLast_4 b d f g x t u c s r * Z ^ 4 +
  scaledLast_5 b d f g x t u c s r * Z ^ 5 +
  scaledLast_6 b d f g x t u c s r * Z ^ 6 +
  scaledLast_7 b d f g x t u c s r * Z ^ 7 +
  scaledLast_8 b d f g x t u c s r * Z ^ 8 +
  scaledLast_9 b d f g x t u c s r * Z ^ 9 +
  scaledLast_10 b d f g x t u c s r * Z ^ 10 +
  scaledLast_11 b d f g x t u c s r * Z ^ 11 +
  scaledLast_12 b d f g x t u c s r * Z ^ 12

def scaledPolyS {F : Type*} [CommRing F] (b d f g x t u c s r Z : F) : F :=
  scaledS_0 b d f g x t u c s r * Z ^ 0 +
  scaledS_1 b d f g x t u c s r * Z ^ 1 +
  scaledS_2 b d f g x t u c s r * Z ^ 2 +
  scaledS_3 b d f g x t u c s r * Z ^ 3 +
  scaledS_4 b d f g x t u c s r * Z ^ 4 +
  scaledS_5 b d f g x t u c s r * Z ^ 5 +
  scaledS_6 b d f g x t u c s r * Z ^ 6 +
  scaledS_7 b d f g x t u c s r * Z ^ 7

def scaledPolyR {F : Type*} [CommRing F] (b d f g x t u c s r Z : F) : F :=
  scaledR_0 b d f g x t u c s r * Z ^ 0 +
  scaledR_1 b d f g x t u c s r * Z ^ 1 +
  scaledR_2 b d f g x t u c s r * Z ^ 2 +
  scaledR_3 b d f g x t u c s r * Z ^ 3 +
  scaledR_4 b d f g x t u c s r * Z ^ 4 +
  scaledR_5 b d f g x t u c s r * Z ^ 5 +
  scaledR_6 b d f g x t u c s r * Z ^ 6 +
  scaledR_7 b d f g x t u c s r * Z ^ 7 +
  scaledR_8 b d f g x t u c s r * Z ^ 8 +
  scaledR_9 b d f g x t u c s r * Z ^ 9 +
  scaledR_10 b d f g x t u c s r * Z ^ 10 +
  scaledR_11 b d f g x t u c s r * Z ^ 11

def scaledPolyQuotVal {F : Type*} [CommRing F] (b d f g x t u c s r Z : F) : F :=
  scaledQuotVal_0 b d f g x t u c s r * Z ^ 0 +
  scaledQuotVal_1 b d f g x t u c s r * Z ^ 1 +
  scaledQuotVal_2 b d f g x t u c s r * Z ^ 2 +
  scaledQuotVal_3 b d f g x t u c s r * Z ^ 3 +
  scaledQuotVal_4 b d f g x t u c s r * Z ^ 4 +
  scaledQuotVal_5 b d f g x t u c s r * Z ^ 5 +
  scaledQuotVal_6 b d f g x t u c s r * Z ^ 6 +
  scaledQuotVal_7 b d f g x t u c s r * Z ^ 7 +
  scaledQuotVal_8 b d f g x t u c s r * Z ^ 8 +
  scaledQuotVal_9 b d f g x t u c s r * Z ^ 9 +
  scaledQuotVal_10 b d f g x t u c s r * Z ^ 10 +
  scaledQuotVal_11 b d f g x t u c s r * Z ^ 11 +
  scaledQuotVal_12 b d f g x t u c s r * Z ^ 12 +
  scaledQuotVal_13 b d f g x t u c s r * Z ^ 13 +
  scaledQuotVal_14 b d f g x t u c s r * Z ^ 14 +
  scaledQuotVal_15 b d f g x t u c s r * Z ^ 15 +
  scaledQuotVal_16 b d f g x t u c s r * Z ^ 16 +
  scaledQuotVal_17 b d f g x t u c s r * Z ^ 17 +
  scaledQuotVal_18 b d f g x t u c s r * Z ^ 18 +
  scaledQuotVal_19 b d f g x t u c s r * Z ^ 19 +
  scaledQuotVal_20 b d f g x t u c s r * Z ^ 20

lemma scaled_inner_div {F : Type*} [CommRing F] (b d f g x t u c s r Z : F) :
    scaledPolyOctic b d f g x t u c s r Z * scaledPolyLast b d f g x t u c s r Z +
      scaledPolyS b d f g x t u c s r Z =
    scaledPolyQuotVal b d f g x t u c s r Z := by
  have h : scaledPolyOctic b d f g x t u c s r Z * scaledPolyLast b d f g x t u c s r Z +
      scaledPolyS b d f g x t u c s r Z =
      scaledQuot_0 b d f g x t u c s r * Z ^ 0 +
      scaledQuot_1 b d f g x t u c s r * Z ^ 1 +
      scaledQuot_2 b d f g x t u c s r * Z ^ 2 +
      scaledQuot_3 b d f g x t u c s r * Z ^ 3 +
      scaledQuot_4 b d f g x t u c s r * Z ^ 4 +
      scaledQuot_5 b d f g x t u c s r * Z ^ 5 +
      scaledQuot_6 b d f g x t u c s r * Z ^ 6 +
      scaledQuot_7 b d f g x t u c s r * Z ^ 7 +
      scaledQuot_8 b d f g x t u c s r * Z ^ 8 +
      scaledQuot_9 b d f g x t u c s r * Z ^ 9 +
      scaledQuot_10 b d f g x t u c s r * Z ^ 10 +
      scaledQuot_11 b d f g x t u c s r * Z ^ 11 +
      scaledQuot_12 b d f g x t u c s r * Z ^ 12 +
      scaledQuot_13 b d f g x t u c s r * Z ^ 13 +
      scaledQuot_14 b d f g x t u c s r * Z ^ 14 +
      scaledQuot_15 b d f g x t u c s r * Z ^ 15 +
      scaledQuot_16 b d f g x t u c s r * Z ^ 16 +
      scaledQuot_17 b d f g x t u c s r * Z ^ 17 +
      scaledQuot_18 b d f g x t u c s r * Z ^ 18 +
      scaledQuot_19 b d f g x t u c s r * Z ^ 19 +
      scaledQuot_20 b d f g x t u c s r * Z ^ 20 := by
    unfold scaledPolyOctic scaledPolyLast scaledPolyS scaledQuot_0 scaledQuot_1 scaledQuot_2 scaledQuot_3 scaledQuot_4 scaledQuot_5 scaledQuot_6 scaledQuot_7 scaledQuot_8 scaledQuot_9 scaledQuot_10 scaledQuot_11 scaledQuot_12 scaledQuot_13 scaledQuot_14 scaledQuot_15 scaledQuot_16 scaledQuot_17 scaledQuot_18 scaledQuot_19 scaledQuot_20
    ring
  rw [h, scaledQuot_0_eq, scaledQuot_1_eq, scaledQuot_2_eq, scaledQuot_3_eq, scaledQuot_4_eq, scaledQuot_5_eq, scaledQuot_6_eq, scaledQuot_7_eq, scaledQuot_8_eq, scaledQuot_9_eq, scaledQuot_10_eq, scaledQuot_11_eq, scaledQuot_12_eq, scaledQuot_13_eq, scaledQuot_14_eq, scaledQuot_15_eq, scaledQuot_16_eq, scaledQuot_17_eq, scaledQuot_18_eq, scaledQuot_19_eq, scaledQuot_20_eq]
  rfl

theorem prefix_euclidean_division_scaled {F : Type*} [CommRing F]
    (b d f g x t u c s r Z : F) :
    scaledPolyD b d f g x t u c s r Z *
      (scaledPolyOctic b d f g x t u c s r Z * scaledPolyLast b d f g x t u c s r Z +
        scaledPolyS b d f g x t u c s r Z) +
      scaledPolyR b d f g x t u c s r Z = (81 : F) * Z ^ 32 := by
  rw [scaled_inner_div]
  have h : scaledPolyD b d f g x t u c s r Z * scaledPolyQuotVal b d f g x t u c s r Z +
      scaledPolyR b d f g x t u c s r Z =
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_0 b d f g x t u c s r) * Z ^ 0 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_1 b d f g x t u c s r) * Z ^ 1 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_2 b d f g x t u c s r) * Z ^ 2 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_3 b d f g x t u c s r) * Z ^ 3 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_4 b d f g x t u c s r) * Z ^ 4 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_5 b d f g x t u c s r) * Z ^ 5 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_6 b d f g x t u c s r) * Z ^ 6 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_7 b d f g x t u c s r) * Z ^ 7 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_8 b d f g x t u c s r) * Z ^ 8 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_9 b d f g x t u c s r) * Z ^ 9 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_10 b d f g x t u c s r) * Z ^ 10 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r + scaledR_11 b d f g x t u c s r) * Z ^ 11 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_0 b d f g x t u c s r) * Z ^ 12 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_1 b d f g x t u c s r) * Z ^ 13 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_2 b d f g x t u c s r) * Z ^ 14 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_3 b d f g x t u c s r) * Z ^ 15 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_4 b d f g x t u c s r) * Z ^ 16 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_5 b d f g x t u c s r) * Z ^ 17 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_6 b d f g x t u c s r) * Z ^ 18 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_7 b d f g x t u c s r) * Z ^ 19 +
      (scaledD_0 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_1 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_8 b d f g x t u c s r) * Z ^ 20 +
      (scaledD_1 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_2 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_9 b d f g x t u c s r) * Z ^ 21 +
      (scaledD_2 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_3 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_10 b d f g x t u c s r) * Z ^ 22 +
      (scaledD_3 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_4 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_11 b d f g x t u c s r) * Z ^ 23 +
      (scaledD_4 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_5 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_12 b d f g x t u c s r) * Z ^ 24 +
      (scaledD_5 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_6 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_13 b d f g x t u c s r) * Z ^ 25 +
      (scaledD_6 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_7 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_14 b d f g x t u c s r) * Z ^ 26 +
      (scaledD_7 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_8 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_15 b d f g x t u c s r) * Z ^ 27 +
      (scaledD_8 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_9 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_16 b d f g x t u c s r) * Z ^ 28 +
      (scaledD_9 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_10 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_17 b d f g x t u c s r) * Z ^ 29 +
      (scaledD_10 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_11 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_18 b d f g x t u c s r) * Z ^ 30 +
      (scaledD_11 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r + scaledD_12 b d f g x t u c s r * scaledQuotVal_19 b d f g x t u c s r) * Z ^ 31 +
      (scaledD_12 b d f g x t u c s r * scaledQuotVal_20 b d f g x t u c s r) * Z ^ 32 := by
    unfold scaledPolyD scaledPolyQuotVal scaledPolyR
    ring
  rw [h, prefix_div_coeff_0, prefix_div_coeff_1, prefix_div_coeff_2, prefix_div_coeff_3, prefix_div_coeff_4, prefix_div_coeff_5, prefix_div_coeff_6, prefix_div_coeff_7, prefix_div_coeff_8, prefix_div_coeff_9, prefix_div_coeff_10, prefix_div_coeff_11, prefix_div_coeff_12, prefix_div_coeff_13, prefix_div_coeff_14, prefix_div_coeff_15, prefix_div_coeff_16, prefix_div_coeff_17, prefix_div_coeff_18, prefix_div_coeff_19, prefix_div_coeff_20, prefix_div_coeff_21, prefix_div_coeff_22, prefix_div_coeff_23, prefix_div_coeff_24, prefix_div_coeff_25, prefix_div_coeff_26, prefix_div_coeff_27, prefix_div_coeff_28, prefix_div_coeff_29, prefix_div_coeff_30, prefix_div_coeff_31, prefix_div_coeff_32]
  ring

def refinedCNum_0 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((-((330 : F) * b ^ 4) + (180 : F) * b ^ 2 * d ^ 2 + -((1620 : F) * b ^ 2 * d) + (30 : F) * b ^ 2 * f + (510 : F) * b ^ 2 + (120 : F) * d ^ 3 + -((6 : F) * d ^ 2 * f) + -((300 : F) * d ^ 2)) +
  ((18 : F) * d * f + -((36 : F) * d) + f ^ 2 + -((6 : F) * f * t) + (4 : F) * f + -(g ^ 2) + (10 : F)))

theorem refinedCNum_0_eq_cornerNum0 {F : Type*} [CommRing F]
    (b d f g x t u c s r : F) :
    refinedCNum_0 b d f (b * g) x t u c s r = cornerNum0 (b ^ 2) d f g t x u := by
  unfold refinedCNum_0 cornerNum0
  ring

def refinedCNum_1 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((-((66 : F) * b ^ 5) + -((1560 : F) * b ^ 3 * d) + (40 : F) * b ^ 3 * f + (2840 : F) * b ^ 3 + (30 : F) * b ^ 2 * g + (120 : F) * b * d ^ 3 + -((2340 : F) * b * d ^ 2) + (240 : F) * b * d * f) +
  ((2220 : F) * b * d + -((5 : F) * b * f ^ 2) + -((200 : F) * b * f) + (214 : F) * b + -((6 : F) * d ^ 2 * g) + (18 : F) * d * g + -((6 : F) * g * t) + (4 : F) * g))

theorem refinedCNum_1_eq_cornerNum1 {F : Type*} [CommRing F]
    (b d f g x t u c s r : F) :
    refinedCNum_1 b d f (b * g) x t u c s r = b * cornerNum1 (b ^ 2) d f g t x u := by
  unfold refinedCNum_1 cornerNum1
  ring

def refinedCNum_2 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((1116 : F) * b ^ 5 + -((1140 : F) * b ^ 3 * d ^ 2) + (11280 : F) * b ^ 3 * d + -((350 : F) * b ^ 3 * f) + (120 : F) * b ^ 3 * t + -((7750 : F) * b ^ 3) + (120 : F) * b ^ 2 * d * g + -((450 : F) * b ^ 2 * g)) +
  (-((1800 : F) * b * d ^ 3) + (102 : F) * b * d ^ 2 * f + (8640 : F) * b * d ^ 2 + -((1026 : F) * b * d * f) + (720 : F) * b * d * t + -((3564 : F) * b * d) + (28 : F) * b * f ^ 2 + -((18 : F) * b * f * t))) +
  (((352 : F) * b * f + -((3 : F) * b * g ^ 2) + -((600 : F) * b * t) + -((320 : F) * b) + (102 : F) * d ^ 2 * g + -((6 : F) * d * f * g) + -((146 : F) * d * g) + (12 : F) * f * g) +
  (-((18 : F) * g * t))))

theorem refinedCNum_2_eq_cornerNum2 {F : Type*} [CommRing F]
    (b d f g x t u c s r : F) :
    refinedCNum_2 b d f (b * g) x t u c s r = b * cornerNum2 (b ^ 2) d f g t x u := by
  unfold refinedCNum_2 cornerNum2
  ring

def refinedCNum_3 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  -((120 : F) * b ^ 3 * d) + (540 : F) * b ^ 3 + -((360 : F) * b * d ^ 2) + (600 : F) * b * d + (36 : F) * b + (2 : F) * f * g

theorem refinedCNum_3_eq_cornerNum3 {F : Type*} [CommRing F]
    (b d f g x t u c s r : F) :
    refinedCNum_3 b d f (b * g) x t u c s r = b * cornerNum3 (b ^ 2) d f g t x u := by
  unfold refinedCNum_3 cornerNum3
  ring

def refinedCNum_4 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((108 : F) * b ^ 7 + (20736 : F) * b ^ 5 * d + -((198 : F) * b ^ 5 * f) + -((65196 : F) * b ^ 5) + -((990 : F) * b ^ 4 * g) + -((5400 : F) * b ^ 3 * d ^ 3) + (97740 : F) * b ^ 3 * d ^ 2 + -((5040 : F) * b ^ 3 * d * f)) +
  (((1080 : F) * b ^ 3 * d * t + -((174780 : F) * b ^ 3 * d) + (60 : F) * b ^ 3 * f ^ 2 + (10140 : F) * b ^ 3 * f + -((4860 : F) * b ^ 3 * t) + (600 : F) * b ^ 3 + (540 : F) * b ^ 2 * d ^ 2 * g + -((4860 : F) * b ^ 2 * d * g)) +
  ((90 : F) * b ^ 2 * f * g + (1530 : F) * b ^ 2 * g + -((6480 : F) * b * d ^ 4) + (360 : F) * b * d ^ 3 * f + (54720 : F) * b * d ^ 3 + -((8100 : F) * b * d ^ 2 * f) + (3240 : F) * b * d ^ 2 * t + -((53460 : F) * b * d ^ 2)))) +
  (((360 : F) * b * d * f ^ 2 + (8460 : F) * b * d * f + -((5400 : F) * b * d * t) + -((9900 : F) * b * d) + -((5 : F) * b * f ^ 3) + -((300 : F) * b * f ^ 2) + (750 : F) * b * f + -((1080 : F) * b * x)) +
  ((-((324 : F) * b * t) + (1580 : F) * b + (360 : F) * d ^ 3 * g + -((18 : F) * d ^ 2 * f * g) + -((900 : F) * d ^ 2 * g) + (54 : F) * d * f * g + -((108 : F) * d * g) + (3 : F) * f ^ 2 * g) +
  (-((18 : F) * f * g * t) + (12 : F) * f * g + -(g ^ 3) + (30 : F) * g))))

theorem refinedCNum_4_eq_cornerNum4 {F : Type*} [CommRing F]
    (b d f g x t u c s r : F) :
    refinedCNum_4 b d f (b * g) x t u c s r = b * cornerNum4 (b ^ 2) d f g t x u := by
  unfold refinedCNum_4 cornerNum4
  ring

def refinedCNum_5 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((52488 : F) * b ^ 7 * d + -((430920 : F) * b ^ 7) + -((3996 : F) * b ^ 6 * g) + (933120 : F) * b ^ 5 * d ^ 2 + -((23976 : F) * b ^ 5 * d * f) + -((4805892 : F) * b ^ 5 * d) + (134784 : F) * b ^ 5 * f + -((23328 : F) * b ^ 5 * t)) +
  (((3321324 : F) * b ^ 5 + -((71280 : F) * b ^ 4 * d * g) + (1620 : F) * b ^ 4 * f * g + (108540 : F) * b ^ 4 * g + -((76140 : F) * b ^ 3 * d ^ 4) + (2533680 : F) * b ^ 3 * d ^ 3 + -((187920 : F) * b ^ 3 * d ^ 2 * f) + (9720 : F) * b ^ 3 * d ^ 2 * t) +
  (-((8006040 : F) * b ^ 3 * d ^ 2) + (3240 : F) * b ^ 3 * d * f ^ 2 + (798660 : F) * b ^ 3 * d * f + -((165240 : F) * b ^ 3 * d * t) + (4139100 : F) * b ^ 3 * d + -((12150 : F) * b ^ 3 * f ^ 2) + -((463968 : F) * b ^ 3 * f) + (540 : F) * b ^ 3 * g ^ 2))) +
  ((-((1620 : F) * b ^ 3 * x) + (1620 : F) * b ^ 3 * t ^ 2 + (97200 : F) * b ^ 3 * t + (239760 : F) * b ^ 3 + (5400 : F) * b ^ 2 * d ^ 3 * g + -((192780 : F) * b ^ 2 * d ^ 2 * g) + (12150 : F) * b ^ 2 * d * f * g + (3240 : F) * b ^ 2 * d * g * t) +
  (((283500 : F) * b ^ 2 * d * g + -((180 : F) * b ^ 2 * f ^ 2 * g) + -((16650 : F) * b ^ 2 * f * g) + -((8100 : F) * b ^ 2 * g * t) + -((80424 : F) * b ^ 2 * g) + -((66744 : F) * b * d ^ 5) + (3672 : F) * b * d ^ 4 * f + (813780 : F) * b * d ^ 4) +
  (-((135432 : F) * b * d ^ 3 * f) + (32400 : F) * b * d ^ 3 * t + -((1476144 : F) * b * d ^ 3) + (6696 : F) * b * d ^ 2 * f ^ 2 + (1944 : F) * b * d ^ 2 * f * t + (320652 : F) * b * d ^ 2 * f + (324 : F) * b * d ^ 2 * g ^ 2 + -((106920 : F) * b * d ^ 2 * t))))) +
  ((((444096 : F) * b * d ^ 2 + -((120 : F) * b * d * f ^ 3) + -((18108 : F) * b * d * f ^ 2) + (7128 : F) * b * d * f * t + -((160848 : F) * b * d * f) + (4428 : F) * b * d * g ^ 2 + -((9720 : F) * b * d * x) + (9720 : F) * b * d * t ^ 2) +
  (((31752 : F) * b * d * t + (74424 : F) * b * d + (192 : F) * b * f ^ 3 + (216 : F) * b * f ^ 2 * t + (10764 : F) * b * f ^ 2 + -((144 : F) * b * f * g ^ 2) + -((648 : F) * b * f * t ^ 2) + -((16956 : F) * b * f * t)) +
  (-((3312 : F) * b * f) + -((216 : F) * b * g ^ 2 * t) + -((5526 : F) * b * g ^ 2) + (8100 : F) * b * x + -((8100 : F) * b * t ^ 2) + (11880 : F) * b * t + (2076 : F) * b + (3672 : F) * d ^ 4 * g))) +
  ((-((180 : F) * d ^ 3 * f * g) + -((14832 : F) * d ^ 3 * g) + (2106 : F) * d ^ 2 * f * g + (1944 : F) * d ^ 2 * g * t + (8100 : F) * d ^ 2 * g + -((90 : F) * d * f ^ 2 * g) + -((432 : F) * d * f * g * t) + -((3168 : F) * d * f * g)) +
  ((-((24 : F) * d * g ^ 3) + -((1512 : F) * d * g * t) + (2340 : F) * d * g + (4 : F) * f ^ 3 * g + (222 : F) * f ^ 2 * g + -((216 : F) * f * g * t) + -((114 : F) * f * g) + -((84 : F) * g ^ 3)) +
  (-((648 : F) * g * t ^ 2) + (540 : F) * g * t + -((4 : F) * g))))))

theorem refinedCNum_5_eq_cornerNum5 {F : Type*} [CommRing F]
    (b d f g x t u c s r : F) :
    refinedCNum_5 b d f (b * g) x t u c s r = b * cornerNum5 (b ^ 2) d f g t x u := by
  unfold refinedCNum_5 cornerNum5
  ring

def refinedCNum_6 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  (((((-((82458 : F) * b ^ 8) + (171720 : F) * b ^ 6 * d ^ 2 + -((2041038 : F) * b ^ 6 * d) + (40068 : F) * b ^ 6 * f + -((11988 : F) * b ^ 6 * t) + (2512566 : F) * b ^ 6 + -((23976 : F) * b ^ 5 * d * g) + (93636 : F) * b ^ 5 * g) +
  ((1321920 : F) * b ^ 4 * d ^ 3 + -((55080 : F) * b ^ 4 * d ^ 2 * f) + -((7888590 : F) * b ^ 4 * d ^ 2) + (554040 : F) * b ^ 4 * d * f + -((194400 : F) * b ^ 4 * d * t) + (8765010 : F) * b ^ 4 * d + -((5940 : F) * b ^ 4 * f ^ 2) + (4860 : F) * b ^ 4 * f * t)) +
  ((-((611010 : F) * b ^ 4 * f) + (810 : F) * b ^ 4 * g ^ 2 + (238140 : F) * b ^ 4 * t + -((627210 : F) * b ^ 4) + -((178200 : F) * b ^ 3 * d ^ 2 * g) + (6480 : F) * b ^ 3 * d * f * g + (579960 : F) * b ^ 3 * d * g + -((22680 : F) * b ^ 3 * f * g)) +
  ((3240 : F) * b ^ 3 * g * t + -((295488 : F) * b ^ 3 * g) + -((33372 : F) * b ^ 2 * d ^ 5) + (1382670 : F) * b ^ 2 * d ^ 4 + -((170910 : F) * b ^ 2 * d ^ 3 * f) + (16200 : F) * b ^ 2 * d ^ 3 * t + -((4806540 : F) * b ^ 2 * d ^ 3) + (4320 : F) * b ^ 2 * d ^ 2 * f ^ 2))) +
  ((((771390 : F) * b ^ 2 * d ^ 2 * f + -((520020 : F) * b ^ 2 * d ^ 2 * t) + (3092688 : F) * b ^ 2 * d ^ 2 + -((31995 : F) * b ^ 2 * d * f ^ 2) + (36450 : F) * b ^ 2 * d * f * t + -((565704 : F) * b ^ 2 * d * f) + (7695 : F) * b ^ 2 * d * g ^ 2 + -((4860 : F) * b ^ 2 * d * x)) +
  ((4860 : F) * b ^ 2 * d * t ^ 2 + (753300 : F) * b ^ 2 * d * t + (356886 : F) * b ^ 2 * d + (270 : F) * b ^ 2 * f ^ 3 + -((540 : F) * b ^ 2 * f ^ 2 * t) + (28485 : F) * b ^ 2 * f ^ 2 + -((180 : F) * b ^ 2 * f * g ^ 2) + -((49950 : F) * b ^ 2 * f * t))) +
  ((-((94392 : F) * b ^ 2 * f) + -((12375 : F) * b ^ 2 * g ^ 2) + (2430 : F) * b ^ 2 * x + -((12150 : F) * b ^ 2 * t ^ 2) + -((247104 : F) * b ^ 2 * t) + (161784 : F) * b ^ 2 + (3672 : F) * b * d ^ 4 * g + -((125712 : F) * b * d ^ 3 * g)) +
  ((15012 : F) * b * d ^ 2 * f * g + (1944 : F) * b * d ^ 2 * g * t + (216972 : F) * b * d ^ 2 * g + -((360 : F) * b * d * f ^ 2 * g) + -((28116 : F) * b * d * f * g) + (26568 : F) * b * d * g * t + -((79524 : F) * b * d * g) + (846 : F) * b * f ^ 2 * g)))) +
  ((((-((1188 : F) * b * f * g * t) + (4788 : F) * b * f * g + -((138 : F) * b * g ^ 3) + -((648 : F) * b * g * t ^ 2) + -((33156 : F) * b * g * t) + (12024 : F) * b * g + -((4212 : F) * d ^ 6) + (324 : F) * d ^ 5 * f) +
  ((116964 : F) * d ^ 5 + -((26406 : F) * d ^ 4 * f) + (11016 : F) * d ^ 4 * t + -((316062 : F) * d ^ 4) + (1944 : F) * d ^ 3 * f ^ 2 + -((540 : F) * d ^ 3 * f * t) + (85266 : F) * d ^ 3 * f + -((90 : F) * d ^ 3 * g ^ 2))) +
  ((-((44496 : F) * d ^ 3 * t) + (226584 : F) * d ^ 3 + -((48 : F) * d ^ 2 * f ^ 3) + -((7497 : F) * d ^ 2 * f ^ 2) + (6318 : F) * d ^ 2 * f * t + -((77202 : F) * d ^ 2 * f) + (2025 : F) * d ^ 2 * g ^ 2 + -((4860 : F) * d ^ 2 * x)) +
  ((2916 : F) * d ^ 2 * t ^ 2 + (24300 : F) * d ^ 2 * t + (40764 : F) * d ^ 2 + (237 : F) * d * f ^ 3 + -((270 : F) * d * f ^ 2 * t) + (8172 : F) * d * f ^ 2 + -((225 : F) * d * f * g ^ 2) + (405 : F) * d * f * x))) +
  (((-((648 : F) * d * f * t ^ 2) + -((9504 : F) * d * f * t) + -((5148 : F) * d * f) + -((216 : F) * d * g ^ 2 * t) + -((2340 : F) * d * g ^ 2) + (8100 : F) * d * x + -((2268 : F) * d * t ^ 2) + (7020 : F) * d * t) +
  (-((7068 : F) * d) + -((2 : F) * f ^ 4) + (12 : F) * f ^ 3 * t + -((277 : F) * f ^ 3) + (6 : F) * f ^ 2 * g ^ 2 + (666 : F) * f ^ 2 * t + (141 : F) * f ^ 2 + (195 : F) * f * g ^ 2)) +
  ((-((1215 : F) * f * x) + -((324 : F) * f * t ^ 2) + -((342 : F) * f * t) + (81 : F) * f * u + (584 : F) * f + -((756 : F) * g ^ 2 * t) + (213 : F) * g ^ 2 + (486 : F) * x) +
  (-((648 : F) * t ^ 3) + (810 : F) * t ^ 2 + -((12 : F) * t) + (202 : F))))))

theorem refinedCNum_6_eq_cornerNum6 {F : Type*} [CommRing F]
    (b d f g x t u c s r : F) :
    refinedCNum_6 b d f (b * g) x t u c s r = cornerNum6 (b ^ 2) d f g t x u := by
  unfold refinedCNum_6 cornerNum6
  ring

def refinedCNum_7 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((((6966 : F) * b ^ 9 + -((381834 : F) * b ^ 7 * d) + -((3294 : F) * b ^ 7 * f) + (2361366 : F) * b ^ 7 + (36666 : F) * b ^ 6 * g + (275724 : F) * b ^ 5 * d ^ 3 + -((5196150 : F) * b ^ 5 * d ^ 2) + (174474 : F) * b ^ 5 * d * f) +
  (-((68688 : F) * b ^ 5 * d * t) + (18240552 : F) * b ^ 5 * d + (630 : F) * b ^ 5 * f ^ 2 + -((855162 : F) * b ^ 5 * f) + (366444 : F) * b ^ 5 * t + -((8536932 : F) * b ^ 5) + -((53460 : F) * b ^ 4 * d ^ 2 * g) + (555930 : F) * b ^ 4 * d * g)) +
  ((-((13140 : F) * b ^ 4 * f * g) + (4860 : F) * b ^ 4 * g * t + -((643770 : F) * b ^ 4 * g) + (1054620 : F) * b ^ 3 * d ^ 4 + -((62640 : F) * b ^ 3 * d ^ 3 * f) + -((8175060 : F) * b ^ 3 * d ^ 3) + (960660 : F) * b ^ 3 * d ^ 2 * f + -((541080 : F) * b ^ 3 * d ^ 2 * t)) +
  ((15759036 : F) * b ^ 3 * d ^ 2 + -((19305 : F) * b ^ 3 * d * f ^ 2) + (20520 : F) * b ^ 3 * d * f * t + -((2751300 : F) * b ^ 3 * d * f) + (3240 : F) * b ^ 3 * d * g ^ 2 + (2160000 : F) * b ^ 3 * d * t + (732402 : F) * b ^ 3 * d + -((75 : F) * b ^ 3 * f ^ 3)))) +
  ((((78615 : F) * b ^ 3 * f ^ 2 + -((77760 : F) * b ^ 3 * f * t) + (737910 : F) * b ^ 3 * f + -((11610 : F) * b ^ 3 * g ^ 2) + (17820 : F) * b ^ 3 * x + (1620 : F) * b ^ 3 * t ^ 2 + -((1115856 : F) * b ^ 3 * t) + -((3572394 : F) * b ^ 3)) +
  (-((169290 : F) * b ^ 2 * d ^ 3 * g) + (9126 : F) * b ^ 2 * d ^ 2 * f * g + (687150 : F) * b ^ 2 * d ^ 2 * g + -((69228 : F) * b ^ 2 * d * f * g) + (39690 : F) * b ^ 2 * d * g * t + -((250398 : F) * b ^ 2 * d * g) + (999 : F) * b ^ 2 * f ^ 2 * g + -((1134 : F) * b ^ 2 * f * g * t))) +
  (((49356 : F) * b ^ 2 * f * g + -((63 : F) * b ^ 2 * g ^ 3) + -((58050 : F) * b ^ 2 * g * t) + -((244836 : F) * b ^ 2 * g) + -((4212 : F) * b * d ^ 6) + (301644 : F) * b * d ^ 5 + -((56160 : F) * b * d ^ 4 * f) + (11016 : F) * b * d ^ 4 * t) +
  (-((1734750 : F) * b * d ^ 4) + (2250 : F) * b * d ^ 3 * f ^ 2 + (439380 : F) * b * d ^ 3 * f + -((364176 : F) * b * d ^ 3 * t) + (2472912 : F) * b * d ^ 3 + -((28971 : F) * b * d ^ 2 * f ^ 2) + (45360 : F) * b * d ^ 2 * f * t + -((784296 : F) * b * d ^ 2 * f))))) +
  (((((7992 : F) * b * d ^ 2 * g ^ 2 + -((4860 : F) * b * d ^ 2 * x) + (2916 : F) * b * d ^ 2 * t ^ 2 + (718956 : F) * b * d ^ 2 * t + -((371520 : F) * b * d ^ 2) + (405 : F) * b * d * f ^ 3 + -((1080 : F) * b * d * f ^ 2 * t) + (63558 : F) * b * d * f ^ 2) +
  (-((360 : F) * b * d * f * g ^ 2) + -((106920 : F) * b * d * f * t) + (207846 : F) * b * d * f + -((10116 : F) * b * d * g ^ 2) + (30780 : F) * b * d * x + (20412 : F) * b * d * t ^ 2 + -((251964 : F) * b * d * t) + (55188 : F) * b * d)) +
  (((5 : F) * b * f ^ 4 + -((1271 : F) * b * f ^ 3) + (1944 : F) * b * f ^ 2 * t + -((16251 : F) * b * f ^ 2) + (648 : F) * b * f * g ^ 2 + -((1080 : F) * b * f * x) + (47304 : F) * b * f * t + -((3962 : F) * b * f)) +
  (-((648 : F) * b * g ^ 2 * t) + -((3240 : F) * b * g ^ 2) + -((19170 : F) * b * x) + -((648 : F) * b * t ^ 3) + -((33534 : F) * b * t ^ 2) + (13932 : F) * b * t + -((27850 : F) * b) + (324 : F) * d ^ 5 * g))) +
  (((-((21654 : F) * d ^ 4 * g) + (4014 : F) * d ^ 3 * f * g + -((540 : F) * d ^ 3 * g * t) + (54414 : F) * d ^ 3 * g + -((162 : F) * d ^ 2 * f ^ 2 * g) + -((12960 : F) * d ^ 2 * f * g) + (8262 : F) * d ^ 2 * g * t + -((36126 : F) * d ^ 2 * g)) +
  ((684 : F) * d * f ^ 2 * g + -((1026 : F) * d * f * g * t) + (11106 : F) * d * f * g + -((102 : F) * d * g ^ 3) + (405 : F) * d * g * x + -((648 : F) * d * g * t ^ 2) + -((11016 : F) * d * g * t) + (1278 : F) * d * g)) +
  ((-(f ^ 3 * g) + (18 : F) * f ^ 2 * g * t + -((708 : F) * f ^ 2 * g) + (3 : F) * f * g ^ 3 + (1782 : F) * f * g * t + -((246 : F) * f * g) + (18 : F) * g ^ 3 + -((1215 : F) * g * x)) +
  (-((972 : F) * g * t ^ 2) + (198 : F) * g * t + (81 : F) * g * u + -((530 : F) * g))))))

theorem refinedCNum_7_eq_cornerNum7 {F : Type*} [CommRing F]
    (b d f g x t u c s r : F) :
    refinedCNum_7 b d f (b * g) x t u c s r = b * cornerNum7 (b ^ 2) d f g t x u := by
  unfold refinedCNum_7 cornerNum7
  ring

def refinedCNum_8 {F : Type*} [CommRing F] (b d f g x t u c s r : F) : F :=
  ((((((23490 : F) * b ^ 9 + -((215784 : F) * b ^ 7 * d ^ 2) + (2950992 : F) * b ^ 7 * d + -((27648 : F) * b ^ 7 * f) + (15876 : F) * b ^ 7 * t + -((4523094 : F) * b ^ 7) + (38556 : F) * b ^ 6 * d * g + -((265248 : F) * b ^ 6 * g)) +
  (-((3402324 : F) * b ^ 5 * d ^ 3) + (104490 : F) * b ^ 5 * d ^ 2 * f + (16914096 : F) * b ^ 5 * d ^ 2 + -((1151766 : F) * b ^ 5 * d * f) + (780192 : F) * b ^ 5 * d * t + -((10118574 : F) * b ^ 5 * d) + (7434 : F) * b ^ 5 * f ^ 2 + -((8208 : F) * b ^ 5 * f * t))) +
  (((1752174 : F) * b ^ 5 * f + -((1566 : F) * b ^ 5 * g ^ 2) + -((1860300 : F) * b ^ 5 * t) + -((13965498 : F) * b ^ 5) + (587250 : F) * b ^ 4 * d ^ 2 * g + -((15660 : F) * b ^ 4 * d * f * g) + -((1924290 : F) * b ^ 4 * d * g) + (87210 : F) * b ^ 4 * f * g) +
  ((-((41040 : F) * b ^ 4 * g * t) + (476226 : F) * b ^ 4 * g + (249480 : F) * b ^ 3 * d ^ 5 + -((5803650 : F) * b ^ 3 * d ^ 4) + (646110 : F) * b ^ 3 * d ^ 3 * f + -((223560 : F) * b ^ 3 * d ^ 3 * t) + (14871060 : F) * b ^ 3 * d ^ 3 + -((13500 : F) * b ^ 3 * d ^ 2 * f ^ 2)) + (-((2943270 : F) * b ^ 3 * d ^ 2 * f) + (3116880 : F) * b ^ 3 * d ^ 2 * t + (1897452 : F) * b ^ 3 * d ^ 2 + (116370 : F) * b ^ 3 * d * f ^ 2 + -((171450 : F) * b ^ 3 * d * f * t) + (2402244 : F) * b ^ 3 * d * f + -((29295 : F) * b ^ 3 * d * g ^ 2) + (24300 : F) * b ^ 3 * d * x)))) +
  ((((19440 : F) * b ^ 3 * d * t ^ 2 + -((4208220 : F) * b ^ 3 * d * t) + -((18645876 : F) * b ^ 3 * d) + -((630 : F) * b ^ 3 * f ^ 3) + (1260 : F) * b ^ 3 * f ^ 2 * t + -((164880 : F) * b ^ 3 * f ^ 2) + (540 : F) * b ^ 3 * f * g ^ 2 + (340110 : F) * b ^ 3 * f * t) +
  ((1368612 : F) * b ^ 3 * f + (37665 : F) * b ^ 3 * g ^ 2 + -((93150 : F) * b ^ 3 * x) + -((89910 : F) * b ^ 3 * t ^ 2) + -((885528 : F) * b ^ 3 * t) + -((1620 : F) * b ^ 3 * u) + -((147672 : F) * b ^ 3) + -((44064 : F) * b ^ 2 * d ^ 4 * g))) +
  (((840834 : F) * b ^ 2 * d ^ 3 * g + -((89532 : F) * b ^ 2 * d ^ 2 * f * g) + (22032 : F) * b ^ 2 * d ^ 2 * g * t + -((1505844 : F) * b ^ 2 * d ^ 2 * g) + (1620 : F) * b ^ 2 * d * f ^ 2 * g + (234576 : F) * b ^ 2 * d * f * g + -((175446 : F) * b ^ 2 * d * g * t) + -((52974 : F) * b ^ 2 * d * g)) +
  ((-((6894 : F) * b ^ 2 * f ^ 2 * g) + (7128 : F) * b ^ 2 * f * g * t + -((11322 : F) * b ^ 2 * f * g) + (390 : F) * b ^ 2 * g ^ 3 + -((1620 : F) * b ^ 2 * g * x) + -((324 : F) * b ^ 2 * g * t ^ 2) + (25002 : F) * b ^ 2 * g * t + -((67212 : F) * b ^ 2 * g)) + ((93312 : F) * b * d ^ 6 + -((7020 : F) * b * d ^ 5 * f) + -((1066068 : F) * b * d ^ 5) + (266814 : F) * b * d ^ 4 * f + -((225504 : F) * b * d ^ 4 * t) + (869940 : F) * b * d ^ 4 + -((19170 : F) * b * d ^ 3 * f ^ 2) + (12852 : F) * b * d ^ 3 * f * t))))) +
  ((((-((622134 : F) * b * d ^ 3 * f) + (2502 : F) * b * d ^ 3 * g ^ 2 + (1195344 : F) * b * d ^ 3 * t + (2564892 : F) * b * d ^ 3 + (411 : F) * b * d ^ 2 * f ^ 3 + (70776 : F) * b * d ^ 2 * f ^ 2 + -((191646 : F) * b * d ^ 2 * f * t) + (203868 : F) * b * d ^ 2 * f) +
  (-((32589 : F) * b * d ^ 2 * g ^ 2) + (29160 : F) * b * d ^ 2 * x + (56376 : F) * b * d ^ 2 * t ^ 2 + -((482436 : F) * b * d ^ 2 * t) + -((2887224 : F) * b * d ^ 2) + -((2268 : F) * b * d * f ^ 3) + (7398 : F) * b * d * f ^ 2 * t + -((70038 : F) * b * d * f ^ 2))) +
  (((3213 : F) * b * d * f * g ^ 2 + -((2025 : F) * b * d * f * x) + -((648 : F) * b * d * f * t ^ 2) + (186732 : F) * b * d * f * t + (326862 : F) * b * d * f + -((216 : F) * b * d * g ^ 2 * t) + (21546 : F) * b * d * g ^ 2 + -((6480 : F) * b * d * x)) +
  ((-((57348 : F) * b * d * t ^ 2) + -((597024 : F) * b * d * t) + -((9720 : F) * b * d * u) + (208764 : F) * b * d + (9 : F) * b * f ^ 4 + -((54 : F) * b * f ^ 3 * t) + (2889 : F) * b * f ^ 3 + -((42 : F) * b * f ^ 2 * g ^ 2)) + (-((9126 : F) * b * f ^ 2 * t) + -((5778 : F) * b * f ^ 2) + -((1887 : F) * b * f * g ^ 2) + (4455 : F) * b * f * x + (4536 : F) * b * f * t ^ 2 + (25434 : F) * b * f * t + (243 : F) * b * f * u + -((19800 : F) * b * f))))) +
  ((((864 : F) * b * g ^ 2 * t + -((5433 : F) * b * g ^ 2) + -((3240 : F) * b * x * t) + -((58320 : F) * b * x) + -((648 : F) * b * t ^ 3) + -((56052 : F) * b * t ^ 2) + (25380 : F) * b * t + (8100 : F) * b * u) +
  (((21870 : F) * b + -((7020 : F) * d ^ 5 * g) + (522 : F) * d ^ 4 * f * g + (73350 : F) * d ^ 4 * g + -((17982 : F) * d ^ 3 * f * g) + (12852 : F) * d ^ 3 * g * t + -((56646 : F) * d ^ 3 * g) + (1287 : F) * d ^ 2 * f ^ 2 * g) + (-((702 : F) * d ^ 2 * f * g * t) + (25722 : F) * d ^ 2 * f * g + -((45 : F) * d ^ 2 * g ^ 3) + -((21654 : F) * d ^ 2 * g * t) + -((19260 : F) * d ^ 2 * g) + -((28 : F) * d * f ^ 3 * g) + -((2616 : F) * d * f ^ 2 * g) + (3834 : F) * d * f * g * t))) +
  ((-((2766 : F) * d * f * g) + (240 : F) * d * g ^ 3 + -((2025 : F) * d * g * x) + -((648 : F) * d * g * t ^ 2) + -((11124 : F) * d * g * t) + (5518 : F) * d * g + (73 : F) * f ^ 3 * g + -((108 : F) * f ^ 2 * g * t)) +
  (((393 : F) * f ^ 2 * g + -((19 : F) * f * g ^ 3) + (108 : F) * f * g * x + -((108 : F) * f * g * t ^ 2) + (216 : F) * f * g * t + -((330 : F) * f * g) + -((18 : F) * g ^ 3 * t) + -((95 : F) * g ^ 3)) + (-((945 : F) * g * x) + -((1728 : F) * g * t ^ 2) + (1134 : F) * g * t + (243 : F) * g * u + (296 : F) * g))))))

theorem refinedCNum_8_eq_cornerNum8 {F : Type*} [CommRing F]
    (b d f g x t u c s r : F) :
    refinedCNum_8 b d f (b * g) x t u c s r = b * cornerNum8 (b ^ 2) d f g t x u := by
  unfold refinedCNum_8 cornerNum8
  ring

end MultiplicationBudget.BReflection
