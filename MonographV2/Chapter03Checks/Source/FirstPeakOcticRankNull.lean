import FirstPeakOcticRankCore
import FirstPeakOcticMatrix

/-! Exact coordinate reductions for the finite odd chart with g = 0.
The Null certificate uses only integer identities in the original four affine variables. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.Null
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 48000000
set_option maxRecDepth 80000
variable {K : Type} [Field K]

def q0 : IP := [(0,0xa707511a35b9a807e0),(64,0x350af6ac18914d4b80),(128,0xc57c249e59fde1b20),(4096,0xfe8d2ce9d41446280),(4160,0x47b414a58c88cb000),(4224,0x2f15171f6fada0f40),(8192,0x2da6e26b252b33b40),(8256,-0xb5a82e2cf828c380),(12288,-0x9dd0266df3a96000),(262144,-0x124eed970d1bfac948),(262208,-0x92785628715dc3b0),(262272,-0x30cc4d741abccc4a8),(266240,0xe5da65c6790a9ce0),(266304,-0x2525af94458877a40),(270336,-0xad982a45bf3a5000)]

def q1 : IP := [(0,-0x1a193fe20bea3ece8),(64,-0x55872901bdd398218),(128,0x10fe0adf4ba9c99a8),(192,0x984aa3fe66ea3008),(4096,0x36b0016dc36ba9ec0),(4160,-0x238d6f4822c1870e0),(4224,-0x58c5159dd90f4600),(8192,-0x123f4471835f95800),(262144,614258726485628880),(262208,0x36d74499c304f178)]

def q2 : IP := [(0,-0x7522209f457711380),(64,-0xe172f860ee66462d8),(128,-0x4c78fb6cd69db260),(192,0xc8fbd6b78e6cd158),(4096,-0xf2a35b8dbc1783b0),(4160,-0x127b3a1c268b7b2b0),(4224,-0x707c1be05f322ce0),(8192,-0x80e174b7a91fa800),(8256,-0x2774099b7cea5800),(262144,0x970de2ef467b30cc),(262208,0x9fbfcc1b2f85c124)]

def q3 : IP := [(0,0x2a399d48f691c422b0),(64,-0x2fe0e7dcff747a000),(4096,-0x176a1b065b13a4e60),(262144,-0x4d14aa95feb69fa14)]

def q4 : IP := [(0,0xa4b3b84d741f2d98),(64,-0xfd09087243a8e9d8),(4096,0x6d811fa95b786cf8),(4160,0x32c38bff77a36558),(8192,-0x1d9707349dafc200),(262144,-987925656308366430)]

def q5 : IP := [(0,-0x134eef2d64d5ce420),(64,-0x30c13e6e21bab5348),(4096,-0x57579cf993fe1150),(4160,303943946094123480),(8192,-0x165b5ac70b0d5400),(262144,0x1eedd0f2eb784b02),(262208,0x21150a739380d21a)]

def q6 : IP := [(0,-0x4f35ac08aed93d6a0),(64,0xcf6fe5d8beb17b100),(128,0x18343523dd652bb0),(4096,0x381507c5e7d495840),(4160,-0x1e55f183039f98ae0),(4224,0x1220a895741bdf200),(8192,-0x662bea028683bfc0),(8256,0xa7d7a0b9f4265d80),(12288,0x1f9007af9721e000),(262144,0xa7fe8ade32bbf2d8),(262208,-0xa1d2cf57e6149c90),(262272,-0x2fe2535e90aaa90c)]

def q7 : IP := [(0,0x830a2a03143121528),(64,-0x1b46638680943252c0),(128,0x15290a11ec473a878),(4096,-0x66119f85775f1e080),(4160,0x132ec0b7055532aa0),(4224,0x4729afbdcdd5fe70),(8192,0x2fb7d55b07eb7cf0),(8256,0x25775e4b91dfba60),(12288,-947635942732646400),(262144,-0x10fc57c3acb016166),(262208,0x1e60d61ddd3cc84c4),(262272,-0x10649ed105acdd5e),(524288,-102376454414271480),(524352,-658617104205577620)]

def q8 : IP := [(0,-0x76d2c61a212d3ece8),(64,0x1389c8c3e569c04e00),(128,-0x12a8aaef2df8cb658),(4096,0x5656a3df440afbdc0),(4160,-0x40b4cf436f6664cc0),(4224,0xbc545c7dbeb683d0),(8192,-0xd3ecd6664c7aa130),(8256,-0x2d6a0b8b3e0a30e0),(12288,-0x2774099b7cea5800),(262144,0xfbce8930680ee756),(262208,-0xf29cb245ebc23ce4),(262272,-0x47d37d0dd8fffd92)]

def q9 : IP := [(0,0x37659ec3ed167a928),(64,-0x81f7a9c51eaccc340),(128,0x2335890620465ac60),(4096,-0x1aa9264b30b3ad030),(4160,-93769983973044960),(4224,-0x2d1f98e3150304c0),(8192,-0x69356ef3f7c64000),(8256,0x1a4d5bbcfdf19000),(262144,-0x9755eabd1b9d9b5e),(262208,0x825fe12b75348e48),(524288,329308552102788810)]

def q10 : IP := [(0,301041718665551880),(64,0x2a8f06fd54d95000),(4096,0x14d01805a64a59b0),(262144,-1478612590664958)]

def p0 : IP := [(0,-16),(64,20),(262144,2),(266240,1)]

theorem read_p0 (x t c r : K) :
    Integer.read (point x t c r) p0=((-16)*(x^0*(t^0*(c^0*(r^0*1))))+((20)*(x^0*(t^1*(c^0*(r^0*1))))+((2)*(x^0*(t^0*(c^0*(r^1*1))))+((1)*(x^0*(t^0*(c^1*(r^1*1))))+0)))) := by
  simp only [p0,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p1 : IP := [(0,12),(64,56),(128,36),(192,-8),(4096,40),(262144,-1),(262208,-6),(262272,-3),(266240,-4)]

theorem read_p1 (x t c r : K) :
    Integer.read (point x t c r) p1=((12)*(x^0*(t^0*(c^0*(r^0*1))))+((56)*(x^0*(t^1*(c^0*(r^0*1))))+((36)*(x^0*(t^2*(c^0*(r^0*1))))+((-8)*(x^0*(t^3*(c^0*(r^0*1))))+((40)*(x^0*(t^0*(c^1*(r^0*1))))+((-1)*(x^0*(t^0*(c^0*(r^1*1))))+((-6)*(x^0*(t^1*(c^0*(r^1*1))))+((-3)*(x^0*(t^2*(c^0*(r^1*1))))+((-4)*(x^0*(t^0*(c^1*(r^1*1))))+0))))))))) := by
  simp only [p1,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p2 : IP := [(0,-240),(524288,3)]

theorem read_p2 (x t c r : K) :
    Integer.read (point x t c r) p2=((-240)*(x^0*(t^0*(c^0*(r^0*1))))+((3)*(x^0*(t^0*(c^0*(r^2*1))))+0)) := by
  simp only [p2,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p3 : IP := [(0,-128),(64,-80),(262144,32),(266240,-4),(524288,-2)]

theorem read_p3 (x t c r : K) :
    Integer.read (point x t c r) p3=((-128)*(x^0*(t^0*(c^0*(r^0*1))))+((-80)*(x^0*(t^1*(c^0*(r^0*1))))+((32)*(x^0*(t^0*(c^0*(r^1*1))))+((-4)*(x^0*(t^0*(c^1*(r^1*1))))+((-2)*(x^0*(t^0*(c^0*(r^2*1))))+0))))) := by
  simp only [p3,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p4 : IP := [(0,1656),(64,-4752),(128,648),(192,-144),(4096,-1200),(262144,-354),(262208,612),(262272,-54),(266240,120),(524288,18),(524352,-12)]

theorem read_p4 (x t c r : K) :
    Integer.read (point x t c r) p4=((1656)*(x^0*(t^0*(c^0*(r^0*1))))+((-4752)*(x^0*(t^1*(c^0*(r^0*1))))+((648)*(x^0*(t^2*(c^0*(r^0*1))))+((-144)*(x^0*(t^3*(c^0*(r^0*1))))+((-1200)*(x^0*(t^0*(c^1*(r^0*1))))+((-354)*(x^0*(t^0*(c^0*(r^1*1))))+((612)*(x^0*(t^1*(c^0*(r^1*1))))+((-54)*(x^0*(t^2*(c^0*(r^1*1))))+((120)*(x^0*(t^0*(c^1*(r^1*1))))+((18)*(x^0*(t^0*(c^0*(r^2*1))))+((-12)*(x^0*(t^1*(c^0*(r^2*1))))+0))))))))))) := by
  simp only [p4,Integer.read,read_key]
  norm_num [evalMKey_zero]

def wa : List (IP × IP) := [(p0,q0),(p1,q3),(p2,q6),(p3,q8),(p4,q10)]

theorem okA : admissible wa=true := by decide +kernel
theorem checkA : collect 8 (blocks wa)=[] := by decide +kernel

def p5 : IP := [(262144,3)]

theorem read_p5 (x t c r : K) :
    Integer.read (point x t c r) p5=((3)*(x^0*(t^0*(c^0*(r^1*1))))+0) := by
  simp only [p5,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p6 : IP := [(0,12),(4096,6)]

theorem read_p6 (x t c r : K) :
    Integer.read (point x t c r) p6=((12)*(x^0*(t^0*(c^0*(r^0*1))))+((6)*(x^0*(t^0*(c^1*(r^0*1))))+0)) := by
  simp only [p6,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p7 : IP := [(0,16),(4096,-2),(262144,-2)]

theorem read_p7 (x t c r : K) :
    Integer.read (point x t c r) p7=((16)*(x^0*(t^0*(c^0*(r^0*1))))+((-2)*(x^0*(t^0*(c^1*(r^0*1))))+((-2)*(x^0*(t^0*(c^0*(r^1*1))))+0))) := by
  simp only [p7,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p8 : IP := [(0,-3),(64,-18),(128,-9),(4096,-12)]

theorem read_p8 (x t c r : K) :
    Integer.read (point x t c r) p8=((-3)*(x^0*(t^0*(c^0*(r^0*1))))+((-18)*(x^0*(t^1*(c^0*(r^0*1))))+((-9)*(x^0*(t^2*(c^0*(r^0*1))))+((-12)*(x^0*(t^0*(c^1*(r^0*1))))+0)))) := by
  simp only [p8,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p9 : IP := [(0,-177),(64,306),(128,-27),(4096,60),(262144,18),(262208,-12)]

theorem read_p9 (x t c r : K) :
    Integer.read (point x t c r) p9=((-177)*(x^0*(t^0*(c^0*(r^0*1))))+((306)*(x^0*(t^1*(c^0*(r^0*1))))+((-27)*(x^0*(t^2*(c^0*(r^0*1))))+((60)*(x^0*(t^0*(c^1*(r^0*1))))+((18)*(x^0*(t^0*(c^0*(r^1*1))))+((-12)*(x^0*(t^1*(c^0*(r^1*1))))+0)))))) := by
  simp only [p9,Integer.read,read_key]
  norm_num [evalMKey_zero]

def ws : List (IP × IP) := [(p0,q1),(p1,q4),(p5,q6),(p6,q7),(p7,q8),(p8,q9),(p9,q10)]

theorem okS : admissible ws=true := by decide +kernel
theorem checkS : collect 8 (blocks ws)=[] := by decide +kernel

def p10 : IP := [(0,20)]

theorem read_p10 (x t c r : K) :
    Integer.read (point x t c r) p10=((20)*(x^0*(t^0*(c^0*(r^0*1))))+0) := by
  simp only [p10,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p11 : IP := [(0,7),(64,-6),(128,-3)]

theorem read_p11 (x t c r : K) :
    Integer.read (point x t c r) p11=((7)*(x^0*(t^0*(c^0*(r^0*1))))+((-6)*(x^0*(t^1*(c^0*(r^0*1))))+((-3)*(x^0*(t^2*(c^0*(r^0*1))))+0))) := by
  simp only [p11,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p12 : IP := [(0,7),(64,14),(128,-3),(262144,-1),(262208,-1)]

theorem read_p12 (x t c r : K) :
    Integer.read (point x t c r) p12=((7)*(x^0*(t^0*(c^0*(r^0*1))))+((14)*(x^0*(t^1*(c^0*(r^0*1))))+((-3)*(x^0*(t^2*(c^0*(r^0*1))))+((-1)*(x^0*(t^0*(c^0*(r^1*1))))+((-1)*(x^0*(t^1*(c^0*(r^1*1))))+0))))) := by
  simp only [p12,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p13 : IP := [(0,-2),(64,-8),(128,-18),(4096,-6),(4160,-6)]

theorem read_p13 (x t c r : K) :
    Integer.read (point x t c r) p13=((-2)*(x^0*(t^0*(c^0*(r^0*1))))+((-8)*(x^0*(t^1*(c^0*(r^0*1))))+((-18)*(x^0*(t^2*(c^0*(r^0*1))))+((-6)*(x^0*(t^0*(c^1*(r^0*1))))+((-6)*(x^0*(t^1*(c^1*(r^0*1))))+0))))) := by
  simp only [p13,Integer.read,read_key]
  norm_num [evalMKey_zero]

def p14 : IP := [(0,-126),(64,336),(128,-54),(4096,102),(4160,-18),(262144,14),(262208,-18),(266240,-4)]

theorem read_p14 (x t c r : K) :
    Integer.read (point x t c r) p14=((-126)*(x^0*(t^0*(c^0*(r^0*1))))+((336)*(x^0*(t^1*(c^0*(r^0*1))))+((-54)*(x^0*(t^2*(c^0*(r^0*1))))+((102)*(x^0*(t^0*(c^1*(r^0*1))))+((-18)*(x^0*(t^1*(c^1*(r^0*1))))+((14)*(x^0*(t^0*(c^0*(r^1*1))))+((-18)*(x^0*(t^1*(c^0*(r^1*1))))+((-4)*(x^0*(t^0*(c^1*(r^1*1))))+0)))))))) := by
  simp only [p14,Integer.read,read_key]
  norm_num [evalMKey_zero]

def wf : List (IP × IP) := [(p0,q2),(p1,q5),(p10,q6),(p11,q7),(p12,q8),(p13,q9),(p14,q10)]

theorem okF : admissible wf=true := by decide +kernel
theorem checkF : collect 8 (blocks wf)=[(0,69571522620147072)] := by decide +kernel


theorem identity_a (x t c r : K) :
    (-16+2*r+20*t+c*r)*Integer.read (point x t c r) q0+
    (12+40*c-r+56*t-4*c*r-6*r*t+36*t^2-3*r*t^2-8*t^3)*Integer.read (point x t c r) q3+
    (-240+3*r^2)*Integer.read (point x t c r) q6+
    (-128+32*r-80*t-4*c*r-2*r^2)*Integer.read (point x t c r) q8+
    (1656-1200*c-354*r-4752*t+120*c*r+18*r^2+612*r*t+648*t^2-12*r^2*t-54*r*t^2-144*t^3)*Integer.read (point x t c r) q10=0 := by
  have v := exact_zero (point x t c r) okA checkA
  simp only [wa,pairing,read_p0,read_p1,read_p2,read_p3,read_p4,add_zero] at v
  linear_combination v

theorem identity_s (x t c r : K) :
    (-16+2*r+20*t+c*r)*Integer.read (point x t c r) q1+
    (12+40*c-r+56*t-4*c*r-6*r*t+36*t^2-3*r*t^2-8*t^3)*Integer.read (point x t c r) q4+
    (3*r)*Integer.read (point x t c r) q6+
    (12+6*c)*Integer.read (point x t c r) q7+
    (16-2*c-2*r)*Integer.read (point x t c r) q8+
    (-3-12*c-18*t-9*t^2)*Integer.read (point x t c r) q9+
    (-177+60*c+18*r+306*t-12*r*t-27*t^2)*Integer.read (point x t c r) q10=0 := by
  have v := exact_zero (point x t c r) okS checkS
  simp only [ws,pairing,read_p0,read_p1,read_p5,read_p6,read_p7,read_p8,read_p9,add_zero] at v
  linear_combination v

theorem identity_f (x t c r : K) :
    (-16+2*r+20*t+c*r)*Integer.read (point x t c r) q2+
    (12+40*c-r+56*t-4*c*r-6*r*t+36*t^2-3*r*t^2-8*t^3)*Integer.read (point x t c r) q5+
    (20)*Integer.read (point x t c r) q6+
    (7-6*t-3*t^2)*Integer.read (point x t c r) q7+
    (7-r+14*t-r*t-3*t^2)*Integer.read (point x t c r) q8+
    (-2-6*c-8*t-6*c*t-18*t^2)*Integer.read (point x t c r) q9+
    (-126+102*c+14*r+336*t-4*c*r-18*c*t-18*r*t-54*t^2)*Integer.read (point x t c r) q10=69571522620147072 := by
  have v := exact_value (point x t c r) okF checkF
  simp only [wf,pairing,read_p0,read_p1,read_p10,read_p11,read_p12,read_p13,read_p14,add_zero] at v
  push_cast at v
  linear_combination v

theorem erase [CharZero K] {x t c r u a f s : K}
    (m : Matrix x t c 1 u a f (s+a*r) 1 0 r (-120*a) 0 0) : f=0 := by
  apply mul_left_cancel₀ (show (69571522620147072:K)≠0 by norm_num)
  have da := identity_a x t c r
  have ds := identity_s x t c r
  have df := identity_f x t c r
  linear_combination
    (1/2)*(Integer.read (point x t c r) q0)*(a*m.row6)+
    (1/2)*(Integer.read (point x t c r) q1)*(s*m.row6)+
    (1/2)*(Integer.read (point x t c r) q2)*(f*m.row6)+
    (1)*(Integer.read (point x t c r) q3)*(a*m.row9)+
    (1)*(Integer.read (point x t c r) q4)*(s*m.row9)+
    (1)*(Integer.read (point x t c r) q5)*(f*m.row9)+
    (3/2)*(Integer.read (point x t c r) q6)*(m.row4)+
    (3)*(Integer.read (point x t c r) q7)*(m.row5-a*m.row6)+
    (1/2)*(Integer.read (point x t c r) q8)*(m.row7)+
    (3)*(Integer.read (point x t c r) q9)*(m.row8-a*m.row9)+
    (3)*(Integer.read (point x t c r) q10)*(m.row10)-
    (a*da+s*ds+f*df)

#print axioms checkA
#print axioms checkS
#print axioms checkF
#print axioms identity_a
#print axioms identity_s
#print axioms identity_f
#print axioms erase
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.Null
