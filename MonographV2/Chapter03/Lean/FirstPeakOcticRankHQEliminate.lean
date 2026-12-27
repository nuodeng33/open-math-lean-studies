import FirstPeakOcticRankHQCheckA0
import FirstPeakOcticRankHQCheckA1
import FirstPeakOcticRankHQCheckA2
import FirstPeakOcticRankHQCheckF0
import FirstPeakOcticRankHQCheckF1
import FirstPeakOcticRankHQCheckF2
import FirstPeakOcticRankHQCheckS0
import FirstPeakOcticRankHQCheckS1
import FirstPeakOcticRankHQCheckH0
import FirstPeakOcticRankHQCheckH1
import FirstPeakOcticRankHQCheckE0
import FirstPeakOcticRankHQCheckE1
import FirstPeakOcticRankHQCheckE2
import FirstPeakOcticMatrix

/-! Recombine the polynomial identities to eliminate the auxiliary coefficient. The elimination of the divisor constant uses multiplication by the odd fifth direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def multiplier0 (x t c r g : K) :=
  Integer.read (place x t c r g) q0d0+
  Integer.read (place x t c r g) q0d1+
  Integer.read (place x t c r g) q0d2+
  Integer.read (place x t c r g) q0d3+
  Integer.read (place x t c r g) q0d4+
  Integer.read (place x t c r g) q0d5+
  Integer.read (place x t c r g) q0d6+
  Integer.read (place x t c r g) q0d7

def multiplier1 (x t c r g : K) :=
  Integer.read (place x t c r g) q1d0+
  Integer.read (place x t c r g) q1d1+
  Integer.read (place x t c r g) q1d2+
  Integer.read (place x t c r g) q1d3+
  Integer.read (place x t c r g) q1d4+
  Integer.read (place x t c r g) q1d5+
  Integer.read (place x t c r g) q1d6+
  Integer.read (place x t c r g) q1d7

def multiplier2 (x t c r g : K) :=
  Integer.read (place x t c r g) q2d0+
  Integer.read (place x t c r g) q2d1+
  Integer.read (place x t c r g) q2d2+
  Integer.read (place x t c r g) q2d3+
  Integer.read (place x t c r g) q2d4+
  Integer.read (place x t c r g) q2d5+
  Integer.read (place x t c r g) q2d6+
  Integer.read (place x t c r g) q2d7

def multiplier3 (x t c r g : K) :=
  Integer.read (place x t c r g) q3d0+
  Integer.read (place x t c r g) q3d1

def multiplier4 (x t c r g : K) :=
  Integer.read (place x t c r g) q4d0+
  Integer.read (place x t c r g) q4d1+
  Integer.read (place x t c r g) q4d2+
  Integer.read (place x t c r g) q4d3+
  Integer.read (place x t c r g) q4d4+
  Integer.read (place x t c r g) q4d5+
  Integer.read (place x t c r g) q4d6+
  Integer.read (place x t c r g) q4d7

def multiplier5 (x t c r g : K) :=
  Integer.read (place x t c r g) q5d0+
  Integer.read (place x t c r g) q5d1+
  Integer.read (place x t c r g) q5d2+
  Integer.read (place x t c r g) q5d3+
  Integer.read (place x t c r g) q5d4+
  Integer.read (place x t c r g) q5d5+
  Integer.read (place x t c r g) q5d6+
  Integer.read (place x t c r g) q5d7

def multiplier6 (x t c r g : K) :=
  Integer.read (place x t c r g) q6d0+
  Integer.read (place x t c r g) q6d1+
  Integer.read (place x t c r g) q6d2

def multiplier7 (x t c r g : K) :=
  Integer.read (place x t c r g) q7d0+
  Integer.read (place x t c r g) q7d1+
  Integer.read (place x t c r g) q7d2+
  Integer.read (place x t c r g) q7d3+
  Integer.read (place x t c r g) q7d4+
  Integer.read (place x t c r g) q7d5+
  Integer.read (place x t c r g) q7d6+
  Integer.read (place x t c r g) q7d7

def multiplier8 (x t c r g : K) :=
  Integer.read (place x t c r g) q8d0+
  Integer.read (place x t c r g) q8d1

def multiplier9 (x t c r g : K) :=
  Integer.read (place x t c r g) q9d0+
  Integer.read (place x t c r g) q9d1+
  Integer.read (place x t c r g) q9d2+
  Integer.read (place x t c r g) q9d3+
  Integer.read (place x t c r g) q9d4+
  Integer.read (place x t c r g) q9d5+
  Integer.read (place x t c r g) q9d6+
  Integer.read (place x t c r g) q9d7

def multiplier10 (x t c r g : K) :=
  Integer.read (place x t c r g) q10d0+
  Integer.read (place x t c r g) q10d1+
  Integer.read (place x t c r g) q10d2+
  Integer.read (place x t c r g) q10d3+
  Integer.read (place x t c r g) q10d4+
  Integer.read (place x t c r g) q10d5+
  Integer.read (place x t c r g) q10d6

def multiplier11 (x t c r g : K) :=
  Integer.read (place x t c r g) q11d0+
  Integer.read (place x t c r g) q11d1+
  Integer.read (place x t c r g) q11d2+
  Integer.read (place x t c r g) q11d3+
  Integer.read (place x t c r g) q11d4

def multiplier12 (x t c r g : K) :=
  Integer.read (place x t c r g) q12d0+
  Integer.read (place x t c r g) q12d1+
  Integer.read (place x t c r g) q12d2+
  Integer.read (place x t c r g) q12d3+
  Integer.read (place x t c r g) q12d4

def multiplier13 (x t c r g : K) :=
  Integer.read (place x t c r g) q13d0+
  Integer.read (place x t c r g) q13d1+
  Integer.read (place x t c r g) q13d2+
  Integer.read (place x t c r g) q13d3+
  Integer.read (place x t c r g) q13d4+
  Integer.read (place x t c r g) q13d5+
  Integer.read (place x t c r g) q13d6+
  Integer.read (place x t c r g) q13d7

def multiplier14 (x t c r g : K) :=
  Integer.read (place x t c r g) q14d0+
  Integer.read (place x t c r g) q14d1+
  Integer.read (place x t c r g) q14d2+
  Integer.read (place x t c r g) q14d3+
  Integer.read (place x t c r g) q14d4+
  Integer.read (place x t c r g) q14d5+
  Integer.read (place x t c r g) q14d6+
  Integer.read (place x t c r g) q14d7

def multiplier15 (x t c r g : K) :=
  Integer.read (place x t c r g) q15d0+
  Integer.read (place x t c r g) q15d1+
  Integer.read (place x t c r g) q15d2+
  Integer.read (place x t c r g) q15d3+
  Integer.read (place x t c r g) q15d4+
  Integer.read (place x t c r g) q15d5+
  Integer.read (place x t c r g) q15d6+
  Integer.read (place x t c r g) q15d7

def multiplier16 (x t c r g : K) :=
  Integer.read (place x t c r g) q16d0+
  Integer.read (place x t c r g) q16d1+
  Integer.read (place x t c r g) q16d2+
  Integer.read (place x t c r g) q16d3+
  Integer.read (place x t c r g) q16d4+
  Integer.read (place x t c r g) q16d5+
  Integer.read (place x t c r g) q16d6+
  Integer.read (place x t c r g) q16d7

def multiplier17 (x t c r g : K) :=
  Integer.read (place x t c r g) q17d0+
  Integer.read (place x t c r g) q17d1+
  Integer.read (place x t c r g) q17d2+
  Integer.read (place x t c r g) q17d3+
  Integer.read (place x t c r g) q17d4+
  Integer.read (place x t c r g) q17d5+
  Integer.read (place x t c r g) q17d6+
  Integer.read (place x t c r g) q17d7

theorem total_a (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*multiplier0 x t c r g+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*multiplier5 x t c r g+
    (4*g^2)*multiplier10 x t c r g+
    (3840*g-480*g^2+5760*g*x+12*g^3-480*g^2*x+96*g*r*x+3840*g*x^2+8*g^3*x-160*g^2*x^2+768*g*x^3)*multiplier12 x t c r g+
    (-480+80*g-2*g^2+6*r^2-2*g^2*t)*multiplier13 x t c r g+
    (-4608+504*g+1152*r-2880*t-144*c*r-16*g^2-72*g*r+1008*g*t-72*r^2-12*c*g^2-72*g^2*t-72*g*r*t-216*g*t^2)*multiplier15 x t c r g+
    (2880-3840*c-480*g-672*r-11520*t+480*c*g+384*c*r+20*g^2+56*g*r+1440*g*t+36*r^2+1440*r*t-12*c*g^2-16*c*g*r-36*g^2*t-72*g*r*t-24*r^2*t)*multiplier17 x t c r g=0 := by
  unfold multiplier0 multiplier5 multiplier10 multiplier12 multiplier13 multiplier15 multiplier17
  linear_combination
    identity_a0 x t c r g+
    identity_a1 x t c r g+
    identity_a2 x t c r g+
    identity_a3 x t c r g+
    identity_a4 x t c r g+
    identity_a5 x t c r g+
    identity_a6 x t c r g+
    identity_a7 x t c r g

theorem total_f (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*multiplier1 x t c r g+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*multiplier6 x t c r g+
    (4*g)*multiplier10 x t c r g+
    (120+180*x+3*r*x+120*x^2+24*x^3)*multiplier11 x t c r g+
    (720-240*g+1080*x+12*g^2-240*g*x+18*r*x+720*x^2+8*g^2*x-80*g*x^2+144*x^3)*multiplier12 x t c r g+
    (40-2*g-2*g*t)*multiplier13 x t c r g+
    (7-6*t-3*t^2)*multiplier14 x t c r g+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*multiplier15 x t c r g+
    (-2-6*c-8*t-6*c*t-18*t^2)*multiplier16 x t c r g+
    (-252+204*c+20*g+28*r+672*t-12*c*g-8*c*r-36*c*t-36*g*t-36*r*t-108*t^2)*multiplier17 x t c r g=0 := by
  unfold multiplier1 multiplier6 multiplier10 multiplier11 multiplier12 multiplier13 multiplier14 multiplier15 multiplier16 multiplier17
  linear_combination
    identity_f0 x t c r g+
    identity_f1 x t c r g+
    identity_f2 x t c r g+
    identity_f3 x t c r g+
    identity_f4 x t c r g+
    identity_f5 x t c r g+
    identity_f6 x t c r g+
    identity_f7 x t c r g

theorem total_s (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*multiplier2 x t c r g+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*multiplier7 x t c r g+
    (-3*g*x)*multiplier11 x t c r g+
    (30*g*x)*multiplier12 x t c r g+
    (6*r)*multiplier13 x t c r g+
    (12+6*c)*multiplier14 x t c r g+
    (576-72*c-36*g-72*r-36*g*t)*multiplier15 x t c r g+
    (-3-12*c-18*t-9*t^2)*multiplier16 x t c r g+
    (-354+120*c+28*g+36*r+612*t-8*c*g-36*g*t-24*r*t-54*t^2)*multiplier17 x t c r g=0 := by
  unfold multiplier2 multiplier7 multiplier11 multiplier12 multiplier13 multiplier14 multiplier15 multiplier16 multiplier17
  linear_combination
    identity_s0 x t c r g+
    identity_s1 x t c r g+
    identity_s2 x t c r g+
    identity_s3 x t c r g+
    identity_s4 x t c r g+
    identity_s5 x t c r g+
    identity_s6 x t c r g+
    identity_s7 x t c r g

theorem total_h (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*multiplier3 x t c r g+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*multiplier8 x t c r g+
    (-6-6*x-x^2)*multiplier10 x t c r g+
    (-240+22*g-480*x+30*g*x-6*r*x-420*x^2+15*g*x^2-3*r*x^2-168*x^3+3*g*x^3-24*x^4)*multiplier12 x t c r g+
    (-2+3*t-2*x-c*x)*multiplier13 x t c r g+
    (6+18*c+24*t+3*x+12*c*x+18*t^2+18*t*x+9*t^2*x)*multiplier15 x t c r g+
    (-2-10*c-20*t-x+12*c*t-6*c*x+24*t^2-14*t*x+4*c*t*x+2*t^3+9*t^2*x)*multiplier17 x t c r g=0 := by
  unfold multiplier3 multiplier8 multiplier10 multiplier12 multiplier13 multiplier15 multiplier17
  linear_combination
    identity_h0 x t c r g+
    identity_h1 x t c r g+
    identity_h2 x t c r g+
    identity_h3 x t c r g+
    identity_h4 x t c r g+
    identity_h5 x t c r g+
    identity_h6 x t c r g+
    identity_h7 x t c r g+
    identity_h8 x t c r g

theorem total_e (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*multiplier4 x t c r g+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*multiplier9 x t c r g+
    (-12-6*x)*multiplier10 x t c r g+
    (-3*g-3*g*x-g*x^2)*multiplier11 x t c r g+
    (-240+66*g-360*x-4*g^2+60*g*x-6*r*x-240*x^2-2*g^2*x+20*g*x^2-48*x^3)*multiplier12 x t c r g+
    (-14+g+6*t)*multiplier13 x t c r g+
    (-2+3*t)*multiplier14 x t c r g+
    (-126+36*c+8*g+18*r+12*g*t+18*t^2)*multiplier15 x t c r g+
    (1+3*c+4*t+3*t^2)*multiplier16 x t c r g+
    (24-54*c-2*g-2*r-168*t+4*c*g+4*c*r+12*c*t+12*g*t+12*r*t+36*t^2)*multiplier17 x t c r g=0x11b01c9177e9d6d15588aaced269a91cc7109023c904d4a0710bc9eda02f07e8fab77b47ce327baf9009b3abaeebd4534ef6fd7ede3e9872e6a72838dda8671164da41fabbef49f3d03285a815cdd31b2c733c398a3b48e94f3e008b2c218256c1df220b1bce0748a241db9047eb3a066ea25b80b6e5cdf278375a3579e7b99d41cc15a3ebd424fe4703a1c033d6fc704ea78bf64c4c86c14fd0cd2b9ec0107c74118cd8eacb59990c7f41fd630f9fd2c33e2aa165f8e8367cdcc0446f16738e0196f6602f3b64036f209cde03ab05f1ebc3bec5efbb93a793dc8509e50b5414c81a4c7b212768580ed8143109a6483aead7c6f3c7301b74dba6afe72f697fe74b8c39e0c6a23403f61dcdcea714c2798ed5cda7fdf14661e40197fa5d72a690e9c0774590e5efdf4a4a915b8c2d70e15370afc7e44acc0ce81cc2dfeec7596294603f050d6909a22047a8d8be20bb2c09f6fdba5eda68729be8618501f0ace029a18f7a73e50a28dae4e0928713077e52e1210725e9202bfdac680ab432666a655c6715ee5e414c9b46bffa7b54f483b1cc2e2830ffd7c973486600b057874bf0d26416c9dac6c4a2d3a8a2f47d498bca14c95643517f6d48748200f47676222cbef7dba864d42496b7bdf4fb3f495a517051d34fc3a32bc6663b855ce220cc1b2cb752b933895ed63505e32a284cec6349db2c7c69f338f936f6dad996f176722545cc3d5f9b41d0f37fa6cac044ca1eb3765f69d8ac786e619c795cdeafd749df753138790ee08d133a33aa174e4091f75e8f6412c8836fe08a565269f55027e8b6ffaff821feb56c43d219a87c2cfdc2453b37a2a4a76d00fc59fe3205bbcc305b2a7db2a98955da57756201c93792b3ebd85bb991bfa851fc50fff93a53aaa3874243fda4decfe7cc12741770d4b412086b4a030c576d4d38f7f0e35f0e318d0fca0a551e35637ee74d1cc3413d705413ab3d0ffed198fbb57be2d9cec391629682191fa70838b92e81c055ff8bdec0fcfeed7fd46ef0e452dd0935fc3fb607ea0e24e3ee1acdca87c6912c56b6c38cf355ee090767119d364167443ca8cf215a46fa730fba7421126f1367ae9f3f3493ce4e6d76ea990563dd0dcb55e229c7e008f6956fdbd7380a8a35cc8232ed01408606d1bfd18a11ea987178c55fdd618d45e85e87128eb9b7c4bd69091c285e9e0d7cc0a9f0ec0a4f2eaa563b7d287254e6edf9357c48ed03f82763550d053ce6520fefc8eaf5e7af0274b453434838bf8c1a9b2566381778b7dd3bed277eff14bdeff9f04b46d0cf1684987a4d6fdf1c56407f1162c4542b05eca9777684017bde1af23426e9ca884cf4000000000 := by
  unfold multiplier4 multiplier9 multiplier10 multiplier11 multiplier12 multiplier13 multiplier14 multiplier15 multiplier16 multiplier17
  linear_combination
    identity_e0 x t c r g+
    identity_e1 x t c r g+
    identity_e2 x t c r g+
    identity_e3 x t c r g+
    identity_e4 x t c r g+
    identity_e5 x t c r g+
    identity_e6 x t c r g+
    identity_e7 x t c r g

theorem erase [CharZero K] {x t c u a f s g r h e : K}
    (m : Matrix x t c 1 u a (f+g*a) (s+r*a) 1 g r (h-120*a) 0 e) : e=0 := by
  apply mul_left_cancel₀ (show (0x11b01c9177e9d6d15588aaced269a91cc7109023c904d4a0710bc9eda02f07e8fab77b47ce327baf9009b3abaeebd4534ef6fd7ede3e9872e6a72838dda8671164da41fabbef49f3d03285a815cdd31b2c733c398a3b48e94f3e008b2c218256c1df220b1bce0748a241db9047eb3a066ea25b80b6e5cdf278375a3579e7b99d41cc15a3ebd424fe4703a1c033d6fc704ea78bf64c4c86c14fd0cd2b9ec0107c74118cd8eacb59990c7f41fd630f9fd2c33e2aa165f8e8367cdcc0446f16738e0196f6602f3b64036f209cde03ab05f1ebc3bec5efbb93a793dc8509e50b5414c81a4c7b212768580ed8143109a6483aead7c6f3c7301b74dba6afe72f697fe74b8c39e0c6a23403f61dcdcea714c2798ed5cda7fdf14661e40197fa5d72a690e9c0774590e5efdf4a4a915b8c2d70e15370afc7e44acc0ce81cc2dfeec7596294603f050d6909a22047a8d8be20bb2c09f6fdba5eda68729be8618501f0ace029a18f7a73e50a28dae4e0928713077e52e1210725e9202bfdac680ab432666a655c6715ee5e414c9b46bffa7b54f483b1cc2e2830ffd7c973486600b057874bf0d26416c9dac6c4a2d3a8a2f47d498bca14c95643517f6d48748200f47676222cbef7dba864d42496b7bdf4fb3f495a517051d34fc3a32bc6663b855ce220cc1b2cb752b933895ed63505e32a284cec6349db2c7c69f338f936f6dad996f176722545cc3d5f9b41d0f37fa6cac044ca1eb3765f69d8ac786e619c795cdeafd749df753138790ee08d133a33aa174e4091f75e8f6412c8836fe08a565269f55027e8b6ffaff821feb56c43d219a87c2cfdc2453b37a2a4a76d00fc59fe3205bbcc305b2a7db2a98955da57756201c93792b3ebd85bb991bfa851fc50fff93a53aaa3874243fda4decfe7cc12741770d4b412086b4a030c576d4d38f7f0e35f0e318d0fca0a551e35637ee74d1cc3413d705413ab3d0ffed198fbb57be2d9cec391629682191fa70838b92e81c055ff8bdec0fcfeed7fd46ef0e452dd0935fc3fb607ea0e24e3ee1acdca87c6912c56b6c38cf355ee090767119d364167443ca8cf215a46fa730fba7421126f1367ae9f3f3493ce4e6d76ea990563dd0dcb55e229c7e008f6956fdbd7380a8a35cc8232ed01408606d1bfd18a11ea987178c55fdd618d45e85e87128eb9b7c4bd69091c285e9e0d7cc0a9f0ec0a4f2eaa563b7d287254e6edf9357c48ed03f82763550d053ce6520fefc8eaf5e7af0274b453434838bf8c1a9b2566381778b7dd3bed277eff14bdeff9f04b46d0cf1684987a4d6fdf1c56407f1162c4542b05eca9777684017bde1af23426e9ca884cf4000000000:K)≠0 by norm_num)
  linear_combination
    (3)*(multiplier0 x t c r g)*(a*m.row6)+
    (3)*(multiplier1 x t c r g)*(f*m.row6)+
    (3)*(multiplier2 x t c r g)*(s*m.row6)+
    (3)*(multiplier3 x t c r g)*(h*m.row6)+
    (3)*(multiplier4 x t c r g)*(e*m.row6)+
    (3)*(multiplier5 x t c r g)*(a*m.row9)+
    (3)*(multiplier6 x t c r g)*(f*m.row9)+
    (3)*(multiplier7 x t c r g)*(s*m.row9)+
    (3)*(multiplier8 x t c r g)*(h*m.row9)+
    (3)*(multiplier9 x t c r g)*(e*m.row9)+
    (6)*(multiplier10 x t c r g)*(m.row0)+
    (3)*(multiplier11 x t c r g)*(g*(m.row1-a*m.row2)-f*m.row2)+
    (6)*(multiplier12 x t c r g)*(g*(m.row3+10*a*m.row2)-(3*f+16*a*g-h-x*h/2-e)*m.row2)+
    (3)*(multiplier13 x t c r g)*(m.row4)+
    (3)*(multiplier14 x t c r g)*(m.row5-a*m.row6)+
    (18)*(multiplier15 x t c r g)*(m.row7)+
    (3)*(multiplier16 x t c r g)*(m.row8-a*m.row9)+
    (6)*(multiplier17 x t c r g)*(m.row10-6*a*m.row9)-
    (a*total_a x t c r g+f*total_f x t c r g+s*total_s x t c r g+h*total_h x t c r g+e*total_e x t c r g)

#print axioms total_a
#print axioms total_f
#print axioms total_s
#print axioms total_h
#print axioms total_e
#print axioms erase
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
