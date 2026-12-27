import FirstPeakOcticRankHPCheckA0
import FirstPeakOcticRankHPCheckA1
import FirstPeakOcticRankHPCheckA2
import FirstPeakOcticRankHPCheckA3
import FirstPeakOcticRankHPCheckA4
import FirstPeakOcticRankHPCheckF0
import FirstPeakOcticRankHPCheckF1
import FirstPeakOcticRankHPCheckF2
import FirstPeakOcticRankHPCheckF3
import FirstPeakOcticRankHPCheckF4
import FirstPeakOcticRankHPCheckS0
import FirstPeakOcticRankHPCheckS1
import FirstPeakOcticRankHPCheckS2
import FirstPeakOcticRankHPCheckH0
import FirstPeakOcticRankHPCheckH1
import FirstPeakOcticRankHPCheckH2
import FirstPeakOcticRankHPCheckE0
import FirstPeakOcticRankHPCheckE1
import FirstPeakOcticRankHPCheckE2
import FirstPeakOcticRankHPCheckE3
import FirstPeakOcticRankHPCheckE4
import FirstPeakOcticRankHPCheckE5
import FirstPeakOcticMatrix

/-! Recombine the polynomial identities to eliminate the auxiliary coefficient. The elimination of the divisor constant uses multiplication by the odd fifth direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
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
    (-4320+720*g-18*g^2+54*r^2-18*g^2*t)*multiplier13 x t c r g+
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
    (360-18*g-18*g*t)*multiplier13 x t c r g+
    (7-6*t-3*t^2)*multiplier14 x t c r g+
    (252-16*g-36*r+504*t-12*c*g-72*g*t-36*r*t-108*t^2)*multiplier15 x t c r g+
    (-6-18*c-24*t-18*c*t-54*t^2)*multiplier16 x t c r g+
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
    (54*r)*multiplier13 x t c r g+
    (12+6*c)*multiplier14 x t c r g+
    (576-72*c-36*g-72*r-36*g*t)*multiplier15 x t c r g+
    (-9-36*c-54*t-27*t^2)*multiplier16 x t c r g+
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
    (-18+27*t-18*x-9*c*x)*multiplier13 x t c r g+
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
    (-240-120*x)*multiplier10 x t c r g+
    (-180*g-180*g*x+g^3-60*g*x^2)*multiplier11 x t c r g+
    (-4800+2520*g-7200*x-240*g^2+2400*g*x-120*r*x-4800*x^2+6*g^3-120*g^2*x+800*g*x^2-960*x^3)*multiplier12 x t c r g+
    (-5400+540*g+1080*t-g^3)*multiplier13 x t c r g+
    (-360+40*g+180*t-g^2+3*r^2-g^2*t)*multiplier14 x t c r g+
    (-5400+720*c+1080*r-1440*t+84*g^2+720*g*t-36*r^2+360*t^2-4*g^3-6*g^2*r-36*g^2*t)*multiplier15 x t c r g+
    (-972+540*c+126*g+288*r-36*c*r-4*g^2-18*g*r+252*g*t-18*r^2+540*t^2-3*c*g^2-18*g^2*t-18*g*r*t-54*g*t^2)*multiplier16 x t c r g+
    (10320-2280*c-1914*g-1680*r-11760*t+240*c*g+60*c*r+240*c*t+112*g^2+204*g*r+1332*g*t+60*r^2+720*r*t+1440*t^2-6*c*g^2-2*g^3-6*g^2*r-36*g^2*t-4*g*r^2-36*g*r*t-54*g*t^2)*multiplier17 x t c r g=0x7209abb2f1f2b39e938540990abb9f40089ac5dd1dc09ee2ab89dc79394d898dc0304e4e97c5958fbf3222bc551b1e020a6fe01bee8945a8e0320b722850bc26f5d3ac0e1ce823c0d81fd25f451eb96591af4a43b6f6c7c1458a2f2264faf34d17884b9dd4242139f9c4c0f241997d309d448cf9c9ca14cc4872c9a39002b89212a2a1e96bf7eb6e3a12fc1cef1b3bc64c6beb6d35bb9dacabc839aa43c5bd4620338c4968cab7ec1bcc64f975e291f07a91adb818fb4ffbf13f7274dd15b42ef31569eeb1172e781586041559f94a6bad73f6d9062b40f08bb4dd587e200725da420e1a73a397fd7a8eb8f116e364ebc0d5508f506f9f175463c814a40c1a1177ff2c971c0dc56355392f391e481384758376e9f75aa7f4d6be9eb7ce336ed60a134f0ec6068b060fe02719eb8fe917bed3e0822860f81f9ad9b5f739a8dfa3f84897caa28acf95b70ec20b4ee1ef9eb937322eead77284d7e2a7154dc70fb562e77150e58d68f3c834cd70a7c61b71914c56311255a1223cec2f02471fe6e0e4260a097fcb43f1a1e43b7b88c1462c9a8ad861a860cc3df9ce48a5908366b10e8233d9098cb3e1e3ed173a94033c87b10a5522c2afcb7a98e9d2af04c26072bdfe0794e6b3c0ff2da55828928adf367f093ad48f9e49f895b814c8a5df7e3e367e564ad2220b5265f7f29d6e9d35b172322593e75d384b24b610511d1987e8535d341e79d5e2720985a3b6d7dbf5bd02432449e7914bb6f47f2533ba077e766c915b31a244e0a1990da9d70457367d8d2b5743e8f019c08f5adae37938b76c605e770d1eb24d3299658abdf3829b1c9f7af7d522d355be1c6ab55cb126278076e3ea31961a584106386a1e8d7c85ea8b9320107be6b6fedbb9194e67ac509de421718b5a3b520f25bb762af8d9ba3d53041e24d706c3dae53641d466124326bc377781f709d281753a77979903945ebf46b203155d775d33d506b6ef363adb7662f373ec513f61ce9eb3062299645e24747d1127d89fac82583b5c8e16a5f32c9a6b2de16e1cf1f083159a55975231347a34518868831da0583a116708e4cf111b22175c5729b049522468592fc560b0fa6bff85f1a1d5a120ff61f7a61cd486b0851128b16bcd3e26177d8a42526375f9e0be948869235db8b13046760fc16139d75e33c7b92880b49959af3869f95634e5298742e3f99211e1fcf79e0a31eda225372e60582988f5cef88a8ac9a77e6a31bcf6c8c5c190606457011bb5c0c4c73ebf99c29c546c4bf747f77082ef32a43a5a320b6b396474137f7b975637ce5afa25acfbaf181750c8155b5053931c6d6ed0694dd4e8394596cede65dbad8b180fbb686d4d483c891ef0a2b2698f5672721d97c8fc6198ad02630e0926f96c6b61398cf30e760f774562a371af4532960f5179dbcc8bcb74c85990f95d68693ab7d0fd1b33762b0de599b1044f13d10ab00969bfde6fb4bb79737c01a84a3620ff515e37d8744e507babffeb23ff527b53f15edc345ede8f7232ba647a9bfc52758e77279dddb8c321773b9a1b0ef312ece449bcde93abb947ce819b2c00e4c6423bad3759f89a175db025da35811c2b70b742a139c4a6859632975f8b14147d3252d38a2d7b25ed4939f2b8012d51418040b86a6671e63b7f7474db66cc7b1dcaa837c834b6b05c35322fa5030df617640513b6b2b8db45e2a09c5b06280fcb157d853efd2e587e56f8145c7d2d9d5166b8b7769d63676c7e3e066ceaf35f3b45541a1bd2c6f1b402de0e2493fc1e821b0c10eb4ca568e949ffb3243d64808492da9adc52111516f6ea451ecb96a3d6d7f6058631da7f6975961a51e868945c4b0758c2a1f70b26ac13954771bc1517a5ef9ea0943a6946cf56574a9555e6128aed2e7f4e8ddfc84d0a505ba8e9ec5cb1f8b97a7afe7a16ee04f01ef8a1a90256606ec15bfa0be9f6a21aff9b1566abb9f9016260ac403479794f51cc6b5409802fa186057204603b3afda73de9e066fa24ee802440c8a37e6d02288275e84e6de2db5faef256233b2b1de46d4a7ddea0672e765083e96af0341827b3694777aacba73c28d145e4cc5a6d7644202a47229b95958d711e232e8c85aad081146a4555ac6c7d012a25c368976ffe8cb1db082b92023b332c10aa5fd047b466f30f5549ff6fe5a0295de5037742a87a412031fc346049fc6d03b969e734d53462f944c20a5fe4f403bce3c394932448dde000f79f1b3708f51723889d55d5569bc836b533f304bf433ee065f803366b4658f468475aa0c88f361e7455aa9a9f3638ffeeb1640339b58a7f3b7747241f5a16ec075bb3e69d0592c0818c1302bf43e78237b9fde4816e0b87b144ba379834abb1f32e59ce2602e8533d70ba634af2a37f192eb25a2cbe2c7beaee89b6120bc7595dc7b569ace33462c4994d9e52af0bd9587d891e08b77ff487eae10f0f71d683f2c2ef84f1210995d9e597872a77b4719f0e28be04692693d8fd125bce1ddf327d87bb30371dfb5a8469f7db24259c5113bc948336addd092dd9bbb3fb40e777d960943b248f78b84d97b370e0af271fe0556ecce8cd77d9147536bf6c9ae640954c609fff73962b573bc8ee28f45bd22d87bb0bbac877bebf2a13f78993737c382139176abf24326317645971c9ba5ff06dac850508b589deb29c499355a2f403f47a3c41ae58b730e13a0650c65fd77958af2e444e8e26b2fb54f7452c97462ee37c7a87cf9bbd9a9a21a062804923f2a818dfd14eda5a6cbc6d673d25eda81dfd89043ac6c56a163c633c038ce8fd747aa93e7902243c595f73eebfe216baefb9426958012827d67d0471e3559a0ff479c875d54f86d9a75b18b50bc480cd89b837be12f6b0f07a069fc46d9b265a8989d3795af09008ccdd3ebd1149593ff95dcb9dc7389dde0d6e0126f2a587e63c6ea5f8a3669966d30c6b2956c8daec7eb14ee5a4cbea8d756a7db566fafd07c542ba284cd854b901d1ae7abc2217dfa5c9b282646107063f775a4ac504e1573fec346f0f3502a1e08f5057746b66c12c73b90e25c95fd03425dc8e09b9698611fcc1822d8f961ff76090d0de8e746c2dbfe7878fd6246e8687888ae2d84e0c776d47f407e039717d4434221cb101a55c1eda9e5d4a5b9a7c4039f13421b24186d55a598cc78c0bd2c26657276c781aa03a5c0ca27767e44d4b45dcf50237bac4caee9bee185572e7ee3c8b6237752639f06d14376918b23934927198bd2b36b599b7753395432257986b744febed6026146443b894e11f20eeb8ac31715ce27fcc5e9142eb05cab0de886d9a82cdbfa855704a35892e73daa0b2bc498184be87cde210ec4ad1b1a145b487ea80a27dc10e23dfcc75095db795b7e045c37f6bbe5a95b4a88bc6dda15a33e165c779780fdadeaa55da33b7ccc3cdd1ca6df4952b89b2c48110bfc25000000000000000 := by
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
    (m : Matrix x t c 1 u a (f+g*a) (s+r*a) 1 g r (h-120*a) e 0) : e=0 := by
  apply mul_left_cancel₀ (show (0x7209abb2f1f2b39e938540990abb9f40089ac5dd1dc09ee2ab89dc79394d898dc0304e4e97c5958fbf3222bc551b1e020a6fe01bee8945a8e0320b722850bc26f5d3ac0e1ce823c0d81fd25f451eb96591af4a43b6f6c7c1458a2f2264faf34d17884b9dd4242139f9c4c0f241997d309d448cf9c9ca14cc4872c9a39002b89212a2a1e96bf7eb6e3a12fc1cef1b3bc64c6beb6d35bb9dacabc839aa43c5bd4620338c4968cab7ec1bcc64f975e291f07a91adb818fb4ffbf13f7274dd15b42ef31569eeb1172e781586041559f94a6bad73f6d9062b40f08bb4dd587e200725da420e1a73a397fd7a8eb8f116e364ebc0d5508f506f9f175463c814a40c1a1177ff2c971c0dc56355392f391e481384758376e9f75aa7f4d6be9eb7ce336ed60a134f0ec6068b060fe02719eb8fe917bed3e0822860f81f9ad9b5f739a8dfa3f84897caa28acf95b70ec20b4ee1ef9eb937322eead77284d7e2a7154dc70fb562e77150e58d68f3c834cd70a7c61b71914c56311255a1223cec2f02471fe6e0e4260a097fcb43f1a1e43b7b88c1462c9a8ad861a860cc3df9ce48a5908366b10e8233d9098cb3e1e3ed173a94033c87b10a5522c2afcb7a98e9d2af04c26072bdfe0794e6b3c0ff2da55828928adf367f093ad48f9e49f895b814c8a5df7e3e367e564ad2220b5265f7f29d6e9d35b172322593e75d384b24b610511d1987e8535d341e79d5e2720985a3b6d7dbf5bd02432449e7914bb6f47f2533ba077e766c915b31a244e0a1990da9d70457367d8d2b5743e8f019c08f5adae37938b76c605e770d1eb24d3299658abdf3829b1c9f7af7d522d355be1c6ab55cb126278076e3ea31961a584106386a1e8d7c85ea8b9320107be6b6fedbb9194e67ac509de421718b5a3b520f25bb762af8d9ba3d53041e24d706c3dae53641d466124326bc377781f709d281753a77979903945ebf46b203155d775d33d506b6ef363adb7662f373ec513f61ce9eb3062299645e24747d1127d89fac82583b5c8e16a5f32c9a6b2de16e1cf1f083159a55975231347a34518868831da0583a116708e4cf111b22175c5729b049522468592fc560b0fa6bff85f1a1d5a120ff61f7a61cd486b0851128b16bcd3e26177d8a42526375f9e0be948869235db8b13046760fc16139d75e33c7b92880b49959af3869f95634e5298742e3f99211e1fcf79e0a31eda225372e60582988f5cef88a8ac9a77e6a31bcf6c8c5c190606457011bb5c0c4c73ebf99c29c546c4bf747f77082ef32a43a5a320b6b396474137f7b975637ce5afa25acfbaf181750c8155b5053931c6d6ed0694dd4e8394596cede65dbad8b180fbb686d4d483c891ef0a2b2698f5672721d97c8fc6198ad02630e0926f96c6b61398cf30e760f774562a371af4532960f5179dbcc8bcb74c85990f95d68693ab7d0fd1b33762b0de599b1044f13d10ab00969bfde6fb4bb79737c01a84a3620ff515e37d8744e507babffeb23ff527b53f15edc345ede8f7232ba647a9bfc52758e77279dddb8c321773b9a1b0ef312ece449bcde93abb947ce819b2c00e4c6423bad3759f89a175db025da35811c2b70b742a139c4a6859632975f8b14147d3252d38a2d7b25ed4939f2b8012d51418040b86a6671e63b7f7474db66cc7b1dcaa837c834b6b05c35322fa5030df617640513b6b2b8db45e2a09c5b06280fcb157d853efd2e587e56f8145c7d2d9d5166b8b7769d63676c7e3e066ceaf35f3b45541a1bd2c6f1b402de0e2493fc1e821b0c10eb4ca568e949ffb3243d64808492da9adc52111516f6ea451ecb96a3d6d7f6058631da7f6975961a51e868945c4b0758c2a1f70b26ac13954771bc1517a5ef9ea0943a6946cf56574a9555e6128aed2e7f4e8ddfc84d0a505ba8e9ec5cb1f8b97a7afe7a16ee04f01ef8a1a90256606ec15bfa0be9f6a21aff9b1566abb9f9016260ac403479794f51cc6b5409802fa186057204603b3afda73de9e066fa24ee802440c8a37e6d02288275e84e6de2db5faef256233b2b1de46d4a7ddea0672e765083e96af0341827b3694777aacba73c28d145e4cc5a6d7644202a47229b95958d711e232e8c85aad081146a4555ac6c7d012a25c368976ffe8cb1db082b92023b332c10aa5fd047b466f30f5549ff6fe5a0295de5037742a87a412031fc346049fc6d03b969e734d53462f944c20a5fe4f403bce3c394932448dde000f79f1b3708f51723889d55d5569bc836b533f304bf433ee065f803366b4658f468475aa0c88f361e7455aa9a9f3638ffeeb1640339b58a7f3b7747241f5a16ec075bb3e69d0592c0818c1302bf43e78237b9fde4816e0b87b144ba379834abb1f32e59ce2602e8533d70ba634af2a37f192eb25a2cbe2c7beaee89b6120bc7595dc7b569ace33462c4994d9e52af0bd9587d891e08b77ff487eae10f0f71d683f2c2ef84f1210995d9e597872a77b4719f0e28be04692693d8fd125bce1ddf327d87bb30371dfb5a8469f7db24259c5113bc948336addd092dd9bbb3fb40e777d960943b248f78b84d97b370e0af271fe0556ecce8cd77d9147536bf6c9ae640954c609fff73962b573bc8ee28f45bd22d87bb0bbac877bebf2a13f78993737c382139176abf24326317645971c9ba5ff06dac850508b589deb29c499355a2f403f47a3c41ae58b730e13a0650c65fd77958af2e444e8e26b2fb54f7452c97462ee37c7a87cf9bbd9a9a21a062804923f2a818dfd14eda5a6cbc6d673d25eda81dfd89043ac6c56a163c633c038ce8fd747aa93e7902243c595f73eebfe216baefb9426958012827d67d0471e3559a0ff479c875d54f86d9a75b18b50bc480cd89b837be12f6b0f07a069fc46d9b265a8989d3795af09008ccdd3ebd1149593ff95dcb9dc7389dde0d6e0126f2a587e63c6ea5f8a3669966d30c6b2956c8daec7eb14ee5a4cbea8d756a7db566fafd07c542ba284cd854b901d1ae7abc2217dfa5c9b282646107063f775a4ac504e1573fec346f0f3502a1e08f5057746b66c12c73b90e25c95fd03425dc8e09b9698611fcc1822d8f961ff76090d0de8e746c2dbfe7878fd6246e8687888ae2d84e0c776d47f407e039717d4434221cb101a55c1eda9e5d4a5b9a7c4039f13421b24186d55a598cc78c0bd2c26657276c781aa03a5c0ca27767e44d4b45dcf50237bac4caee9bee185572e7ee3c8b6237752639f06d14376918b23934927198bd2b36b599b7753395432257986b744febed6026146443b894e11f20eeb8ac31715ce27fcc5e9142eb05cab0de886d9a82cdbfa855704a35892e73daa0b2bc498184be87cde210ec4ad1b1a145b487ea80a27dc10e23dfcc75095db795b7e045c37f6bbe5a95b4a88bc6dda15a33e165c779780fdadeaa55da33b7ccc3cdd1ca6df4952b89b2c48110bfc25000000000000000:K)≠0 by norm_num)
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
    (6)*(multiplier12 x t c r g)*(g*(m.row3+10*a*m.row2)-(3*f+16*a*g-h-x*h/2-20*e)*m.row2)+
    (27)*(multiplier13 x t c r g)*(m.row4)+
    (3)*(multiplier14 x t c r g)*(m.row5-a*m.row6)+
    (18)*(multiplier15 x t c r g)*(m.row7)+
    (9)*(multiplier16 x t c r g)*(m.row8-a*m.row9)+
    (6)*(multiplier17 x t c r g)*(m.row10-6*a*m.row9)-
    (a*total_a x t c r g+f*total_f x t c r g+s*total_s x t c r g+h*total_h x t c r g+e*total_e x t c r g)

#print axioms total_a
#print axioms total_f
#print axioms total_s
#print axioms total_h
#print axioms total_e
#print axioms erase
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
