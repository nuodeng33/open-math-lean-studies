import FirstPeakOcticRankHQRows
import FirstPeakOcticRankHQTable1
import FirstPeakOcticRankHQTable2
import FirstPeakOcticRankHQTable3
import FirstPeakOcticRankHQTable4
import FirstPeakOcticRankHQTable5

/-! Exact integer convolution in the e direction. The identity is split only by the power of the half-difference. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def we0 : List (IP × IP) := [(pe4d0,q4d0),(pe9d0,q9d0),(pe10d0,q10d0),(pe11d0,q11d0),(pe12d0,q12d0),(pe13d0,q13d0),(pe14d0,q14d0),(pe15d0,q15d0),(pe16d0,q16d0),(pe17d0,q17d0)]

theorem valid_e0 : admissible we0=true := by
  simp only [we0,admissible,ok_pe4d0,ok_q4d0,ok_pe9d0,ok_q9d0,ok_pe10d0,ok_q10d0,ok_pe11d0,ok_q11d0,ok_pe12d0,ok_q12d0,ok_pe13d0,ok_q13d0,ok_pe14d0,ok_q14d0,ok_pe15d0,ok_q15d0,ok_pe16d0,ok_q16d0,ok_pe17d0,ok_q17d0,Bool.true_and]

theorem check_e0 : collect 8 (blocks we0)=[(0,0x11b01c9177e9d6d15588aaced269a91cc7109023c904d4a0710bc9eda02f07e8fab77b47ce327baf9009b3abaeebd4534ef6fd7ede3e9872e6a72838dda8671164da41fabbef49f3d03285a815cdd31b2c733c398a3b48e94f3e008b2c218256c1df220b1bce0748a241db9047eb3a066ea25b80b6e5cdf278375a3579e7b99d41cc15a3ebd424fe4703a1c033d6fc704ea78bf64c4c86c14fd0cd2b9ec0107c74118cd8eacb59990c7f41fd630f9fd2c33e2aa165f8e8367cdcc0446f16738e0196f6602f3b64036f209cde03ab05f1ebc3bec5efbb93a793dc8509e50b5414c81a4c7b212768580ed8143109a6483aead7c6f3c7301b74dba6afe72f697fe74b8c39e0c6a23403f61dcdcea714c2798ed5cda7fdf14661e40197fa5d72a690e9c0774590e5efdf4a4a915b8c2d70e15370afc7e44acc0ce81cc2dfeec7596294603f050d6909a22047a8d8be20bb2c09f6fdba5eda68729be8618501f0ace029a18f7a73e50a28dae4e0928713077e52e1210725e9202bfdac680ab432666a655c6715ee5e414c9b46bffa7b54f483b1cc2e2830ffd7c973486600b057874bf0d26416c9dac6c4a2d3a8a2f47d498bca14c95643517f6d48748200f47676222cbef7dba864d42496b7bdf4fb3f495a517051d34fc3a32bc6663b855ce220cc1b2cb752b933895ed63505e32a284cec6349db2c7c69f338f936f6dad996f176722545cc3d5f9b41d0f37fa6cac044ca1eb3765f69d8ac786e619c795cdeafd749df753138790ee08d133a33aa174e4091f75e8f6412c8836fe08a565269f55027e8b6ffaff821feb56c43d219a87c2cfdc2453b37a2a4a76d00fc59fe3205bbcc305b2a7db2a98955da57756201c93792b3ebd85bb991bfa851fc50fff93a53aaa3874243fda4decfe7cc12741770d4b412086b4a030c576d4d38f7f0e35f0e318d0fca0a551e35637ee74d1cc3413d705413ab3d0ffed198fbb57be2d9cec391629682191fa70838b92e81c055ff8bdec0fcfeed7fd46ef0e452dd0935fc3fb607ea0e24e3ee1acdca87c6912c56b6c38cf355ee090767119d364167443ca8cf215a46fa730fba7421126f1367ae9f3f3493ce4e6d76ea990563dd0dcb55e229c7e008f6956fdbd7380a8a35cc8232ed01408606d1bfd18a11ea987178c55fdd618d45e85e87128eb9b7c4bd69091c285e9e0d7cc0a9f0ec0a4f2eaa563b7d287254e6edf9357c48ed03f82763550d053ce6520fefc8eaf5e7af0274b453434838bf8c1a9b2566381778b7dd3bed277eff14bdeff9f04b46d0cf1684987a4d6fdf1c56407f1162c4542b05eca9777684017bde1af23426e9ca884cf4000000000)] := by decide +kernel

theorem identity_e0 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d0+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d0+
    (-12)*Integer.read (place x t c r g) q10d0+
    (-3*g)*Integer.read (place x t c r g) q11d0+
    (-240+66*g-4*g^2)*Integer.read (place x t c r g) q12d0+
    (-14+g+6*t)*Integer.read (place x t c r g) q13d0+
    (-2+3*t)*Integer.read (place x t c r g) q14d0+
    (-126+36*c+8*g+18*r+12*g*t+18*t^2)*Integer.read (place x t c r g) q15d0+
    (1+3*c+4*t+3*t^2)*Integer.read (place x t c r g) q16d0+
    (24-54*c-2*g-2*r-168*t+4*c*g+4*c*r+12*c*t+12*g*t+12*r*t+36*t^2)*Integer.read (place x t c r g) q17d0=0x11b01c9177e9d6d15588aaced269a91cc7109023c904d4a0710bc9eda02f07e8fab77b47ce327baf9009b3abaeebd4534ef6fd7ede3e9872e6a72838dda8671164da41fabbef49f3d03285a815cdd31b2c733c398a3b48e94f3e008b2c218256c1df220b1bce0748a241db9047eb3a066ea25b80b6e5cdf278375a3579e7b99d41cc15a3ebd424fe4703a1c033d6fc704ea78bf64c4c86c14fd0cd2b9ec0107c74118cd8eacb59990c7f41fd630f9fd2c33e2aa165f8e8367cdcc0446f16738e0196f6602f3b64036f209cde03ab05f1ebc3bec5efbb93a793dc8509e50b5414c81a4c7b212768580ed8143109a6483aead7c6f3c7301b74dba6afe72f697fe74b8c39e0c6a23403f61dcdcea714c2798ed5cda7fdf14661e40197fa5d72a690e9c0774590e5efdf4a4a915b8c2d70e15370afc7e44acc0ce81cc2dfeec7596294603f050d6909a22047a8d8be20bb2c09f6fdba5eda68729be8618501f0ace029a18f7a73e50a28dae4e0928713077e52e1210725e9202bfdac680ab432666a655c6715ee5e414c9b46bffa7b54f483b1cc2e2830ffd7c973486600b057874bf0d26416c9dac6c4a2d3a8a2f47d498bca14c95643517f6d48748200f47676222cbef7dba864d42496b7bdf4fb3f495a517051d34fc3a32bc6663b855ce220cc1b2cb752b933895ed63505e32a284cec6349db2c7c69f338f936f6dad996f176722545cc3d5f9b41d0f37fa6cac044ca1eb3765f69d8ac786e619c795cdeafd749df753138790ee08d133a33aa174e4091f75e8f6412c8836fe08a565269f55027e8b6ffaff821feb56c43d219a87c2cfdc2453b37a2a4a76d00fc59fe3205bbcc305b2a7db2a98955da57756201c93792b3ebd85bb991bfa851fc50fff93a53aaa3874243fda4decfe7cc12741770d4b412086b4a030c576d4d38f7f0e35f0e318d0fca0a551e35637ee74d1cc3413d705413ab3d0ffed198fbb57be2d9cec391629682191fa70838b92e81c055ff8bdec0fcfeed7fd46ef0e452dd0935fc3fb607ea0e24e3ee1acdca87c6912c56b6c38cf355ee090767119d364167443ca8cf215a46fa730fba7421126f1367ae9f3f3493ce4e6d76ea990563dd0dcb55e229c7e008f6956fdbd7380a8a35cc8232ed01408606d1bfd18a11ea987178c55fdd618d45e85e87128eb9b7c4bd69091c285e9e0d7cc0a9f0ec0a4f2eaa563b7d287254e6edf9357c48ed03f82763550d053ce6520fefc8eaf5e7af0274b453434838bf8c1a9b2566381778b7dd3bed277eff14bdeff9f04b46d0cf1684987a4d6fdf1c56407f1162c4542b05eca9777684017bde1af23426e9ca884cf4000000000 := by
  have v := exact_value (place x t c r g) valid_e0 check_e0
  simp only [we0,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe11d0,read_pe12d0,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  push_cast at v
  linear_combination v

def we1 : List (IP × IP) := [(pe4d0,q4d1),(pe9d0,q9d1),(pe10d0,q10d1),(pe10d1,q10d0),(pe11d0,q11d1),(pe11d1,q11d0),(pe12d0,q12d1),(pe12d1,q12d0),(pe13d0,q13d1),(pe14d0,q14d1),(pe15d0,q15d1),(pe16d0,q16d1),(pe17d0,q17d1)]

theorem valid_e1 : admissible we1=true := by
  simp only [we1,admissible,ok_pe4d0,ok_q4d1,ok_pe9d0,ok_q9d1,ok_pe10d0,ok_q10d1,ok_pe10d1,ok_q10d0,ok_pe11d0,ok_q11d1,ok_pe11d1,ok_q11d0,ok_pe12d0,ok_q12d1,ok_pe12d1,ok_q12d0,ok_pe13d0,ok_q13d1,ok_pe14d0,ok_q14d1,ok_pe15d0,ok_q15d1,ok_pe16d0,ok_q16d1,ok_pe17d0,ok_q17d1,Bool.true_and]

theorem check_e1 : collect 8 (blocks we1)=[] := by decide +kernel

theorem identity_e1 (x t c r g : K) :
    (-96+7*g+12*r+120*t+6*c*r-6*g*t-3*g*t^2)*Integer.read (place x t c r g) q4d1+
    (36+120*c-2*g-3*r+168*t-6*c*g-12*c*r-8*g*t-18*r*t+108*t^2-6*c*g*t-18*g*t^2-9*r*t^2-24*t^3)*Integer.read (place x t c r g) q9d1+
    (-12)*Integer.read (place x t c r g) q10d1+
    (-6*x)*Integer.read (place x t c r g) q10d0+
    (-3*g)*Integer.read (place x t c r g) q11d1+
    (-3*g*x)*Integer.read (place x t c r g) q11d0+
    (-240+66*g-4*g^2)*Integer.read (place x t c r g) q12d1+
    (-360*x+60*g*x-6*r*x-2*g^2*x)*Integer.read (place x t c r g) q12d0+
    (-14+g+6*t)*Integer.read (place x t c r g) q13d1+
    (-2+3*t)*Integer.read (place x t c r g) q14d1+
    (-126+36*c+8*g+18*r+12*g*t+18*t^2)*Integer.read (place x t c r g) q15d1+
    (1+3*c+4*t+3*t^2)*Integer.read (place x t c r g) q16d1+
    (24-54*c-2*g-2*r-168*t+4*c*g+4*c*r+12*c*t+12*g*t+12*r*t+36*t^2)*Integer.read (place x t c r g) q17d1=0 := by
  have v := exact_zero (place x t c r g) valid_e1 check_e1
  simp only [we1,pairing,read_pe4d0,read_pe9d0,read_pe10d0,read_pe10d1,read_pe11d0,read_pe11d1,read_pe12d0,read_pe12d1,read_pe13d0,read_pe14d0,read_pe15d0,read_pe16d0,read_pe17d0,add_zero] at v
  linear_combination v

#print axioms check_e0
#print axioms identity_e0
#print axioms check_e1
#print axioms identity_e1
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HQ
