import FirstPeakOcticRankFive

/-! The coefficients of each linear direction split by the power of x. No reduction of integers modulo a prime occurs. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
open Integer MultiplicationBudget.BReflection.TransferBase64
set_option maxHeartbeats 72000000
set_option maxRecDepth 92000

variable {K : Type} [Field K]

def pa0d0 : IP := [(0,-96),(64,120),(262144,12),(266240,6),(16777216,7),(16777280,-6),(16777344,-3)]

theorem ok_pa0d0 : safe pa0d0=true := by decide +kernel

theorem read_pa0d0 (x t c r g : K) :
    Integer.read (place x t c r g) pa0d0=((-96)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((12)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((6)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((7)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-3)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+0))))))) := by
  simp only [pa0d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf1d0 : IP := [(0,-96),(64,120),(262144,12),(266240,6),(16777216,7),(16777280,-6),(16777344,-3)]

theorem ok_pf1d0 : safe pf1d0=true := by decide +kernel

theorem read_pf1d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf1d0=((-96)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((12)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((6)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((7)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-3)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+0))))))) := by
  simp only [pf1d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ps2d0 : IP := [(0,-96),(64,120),(262144,12),(266240,6),(16777216,7),(16777280,-6),(16777344,-3)]

theorem ok_ps2d0 : safe ps2d0=true := by decide +kernel

theorem read_ps2d0 (x t c r g : K) :
    Integer.read (place x t c r g) ps2d0=((-96)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((12)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((6)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((7)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-3)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+0))))))) := by
  simp only [ps2d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph3d0 : IP := [(0,-96),(64,120),(262144,12),(266240,6),(16777216,7),(16777280,-6),(16777344,-3)]

theorem ok_ph3d0 : safe ph3d0=true := by decide +kernel

theorem read_ph3d0 (x t c r g : K) :
    Integer.read (place x t c r g) ph3d0=((-96)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((12)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((6)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((7)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-3)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+0))))))) := by
  simp only [ph3d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe4d0 : IP := [(0,-96),(64,120),(262144,12),(266240,6),(16777216,7),(16777280,-6),(16777344,-3)]

theorem ok_pe4d0 : safe pe4d0=true := by decide +kernel

theorem read_pe4d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe4d0=((-96)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((12)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((6)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((7)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-3)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+0))))))) := by
  simp only [pe4d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pa5d0 : IP := [(0,36),(64,168),(128,108),(192,-24),(4096,120),(262144,-3),(262208,-18),(262272,-9),(266240,-12),(16777216,-2),(16777280,-8),(16777344,-18),(16781312,-6),(16781376,-6)]

theorem ok_pa5d0 : safe pa5d0=true := by decide +kernel

theorem read_pa5d0 (x t c r g : K) :
    Integer.read (place x t c r g) pa5d0=((36)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((168)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((108)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((-24)*(x^0*(t^3*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((-3)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-18)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((-9)*(x^0*(t^2*(c^0*(r^1*(g^0*1)))))+((-12)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((-2)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-8)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-18)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^1*(r^0*(g^1*1)))))+0)))))))))))))) := by
  simp only [pa5d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf6d0 : IP := [(0,36),(64,168),(128,108),(192,-24),(4096,120),(262144,-3),(262208,-18),(262272,-9),(266240,-12),(16777216,-2),(16777280,-8),(16777344,-18),(16781312,-6),(16781376,-6)]

theorem ok_pf6d0 : safe pf6d0=true := by decide +kernel

theorem read_pf6d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf6d0=((36)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((168)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((108)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((-24)*(x^0*(t^3*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((-3)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-18)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((-9)*(x^0*(t^2*(c^0*(r^1*(g^0*1)))))+((-12)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((-2)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-8)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-18)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^1*(r^0*(g^1*1)))))+0)))))))))))))) := by
  simp only [pf6d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ps7d0 : IP := [(0,36),(64,168),(128,108),(192,-24),(4096,120),(262144,-3),(262208,-18),(262272,-9),(266240,-12),(16777216,-2),(16777280,-8),(16777344,-18),(16781312,-6),(16781376,-6)]

theorem ok_ps7d0 : safe ps7d0=true := by decide +kernel

theorem read_ps7d0 (x t c r g : K) :
    Integer.read (place x t c r g) ps7d0=((36)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((168)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((108)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((-24)*(x^0*(t^3*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((-3)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-18)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((-9)*(x^0*(t^2*(c^0*(r^1*(g^0*1)))))+((-12)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((-2)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-8)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-18)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^1*(r^0*(g^1*1)))))+0)))))))))))))) := by
  simp only [ps7d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph8d0 : IP := [(0,36),(64,168),(128,108),(192,-24),(4096,120),(262144,-3),(262208,-18),(262272,-9),(266240,-12),(16777216,-2),(16777280,-8),(16777344,-18),(16781312,-6),(16781376,-6)]

theorem ok_ph8d0 : safe ph8d0=true := by decide +kernel

theorem read_ph8d0 (x t c r g : K) :
    Integer.read (place x t c r g) ph8d0=((36)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((168)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((108)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((-24)*(x^0*(t^3*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((-3)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-18)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((-9)*(x^0*(t^2*(c^0*(r^1*(g^0*1)))))+((-12)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((-2)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-8)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-18)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^1*(r^0*(g^1*1)))))+0)))))))))))))) := by
  simp only [ph8d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe9d0 : IP := [(0,36),(64,168),(128,108),(192,-24),(4096,120),(262144,-3),(262208,-18),(262272,-9),(266240,-12),(16777216,-2),(16777280,-8),(16777344,-18),(16781312,-6),(16781376,-6)]

theorem ok_pe9d0 : safe pe9d0=true := by decide +kernel

theorem read_pe9d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe9d0=((36)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((168)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((108)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((-24)*(x^0*(t^3*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((-3)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-18)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((-9)*(x^0*(t^2*(c^0*(r^1*(g^0*1)))))+((-12)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((-2)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-8)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-18)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+((-6)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+((-6)*(x^0*(t^1*(c^1*(r^0*(g^1*1)))))+0)))))))))))))) := by
  simp only [pe9d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pa10d0 : IP := [(33554432,4)]

theorem ok_pa10d0 : safe pa10d0=true := by decide +kernel

theorem read_pa10d0 (x t c r g : K) :
    Integer.read (place x t c r g) pa10d0=((4)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+0) := by
  simp only [pa10d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf10d0 : IP := [(16777216,4)]

theorem ok_pf10d0 : safe pf10d0=true := by decide +kernel

theorem read_pf10d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf10d0=((4)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+0) := by
  simp only [pf10d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph10d0 : IP := [(0,-6)]

theorem ok_ph10d0 : safe ph10d0=true := by decide +kernel

theorem read_ph10d0 (x t c r g : K) :
    Integer.read (place x t c r g) ph10d0=((-6)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [ph10d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph10d1 : IP := [(1,-6)]

theorem ok_ph10d1 : safe ph10d1=true := by decide +kernel

theorem read_ph10d1 (x t c r g : K) :
    Integer.read (place x t c r g) ph10d1=((-6)*(x^1*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [ph10d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph10d2 : IP := [(2,-1)]

theorem ok_ph10d2 : safe ph10d2=true := by decide +kernel

theorem read_ph10d2 (x t c r g : K) :
    Integer.read (place x t c r g) ph10d2=((-1)*(x^2*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [ph10d2,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe10d0 : IP := [(0,-240)]

theorem ok_pe10d0 : safe pe10d0=true := by decide +kernel

theorem read_pe10d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe10d0=((-240)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [pe10d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe10d1 : IP := [(1,-120)]

theorem ok_pe10d1 : safe pe10d1=true := by decide +kernel

theorem read_pe10d1 (x t c r g : K) :
    Integer.read (place x t c r g) pe10d1=((-120)*(x^1*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [pe10d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf11d0 : IP := [(0,120)]

theorem ok_pf11d0 : safe pf11d0=true := by decide +kernel

theorem read_pf11d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf11d0=((120)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [pf11d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf11d1 : IP := [(1,180),(262145,3)]

theorem ok_pf11d1 : safe pf11d1=true := by decide +kernel

theorem read_pf11d1 (x t c r g : K) :
    Integer.read (place x t c r g) pf11d1=((180)*(x^1*(t^0*(c^0*(r^0*(g^0*1)))))+((3)*(x^1*(t^0*(c^0*(r^1*(g^0*1)))))+0)) := by
  simp only [pf11d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf11d2 : IP := [(2,120)]

theorem ok_pf11d2 : safe pf11d2=true := by decide +kernel

theorem read_pf11d2 (x t c r g : K) :
    Integer.read (place x t c r g) pf11d2=((120)*(x^2*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [pf11d2,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf11d3 : IP := [(3,24)]

theorem ok_pf11d3 : safe pf11d3=true := by decide +kernel

theorem read_pf11d3 (x t c r g : K) :
    Integer.read (place x t c r g) pf11d3=((24)*(x^3*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [pf11d3,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ps11d1 : IP := [(16777217,-3)]

theorem ok_ps11d1 : safe ps11d1=true := by decide +kernel

theorem read_ps11d1 (x t c r g : K) :
    Integer.read (place x t c r g) ps11d1=((-3)*(x^1*(t^0*(c^0*(r^0*(g^1*1)))))+0) := by
  simp only [ps11d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe11d0 : IP := [(16777216,-180),(50331648,1)]

theorem ok_pe11d0 : safe pe11d0=true := by decide +kernel

theorem read_pe11d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe11d0=((-180)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((1)*(x^0*(t^0*(c^0*(r^0*(g^3*1)))))+0)) := by
  simp only [pe11d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe11d1 : IP := [(16777217,-180)]

theorem ok_pe11d1 : safe pe11d1=true := by decide +kernel

theorem read_pe11d1 (x t c r g : K) :
    Integer.read (place x t c r g) pe11d1=((-180)*(x^1*(t^0*(c^0*(r^0*(g^1*1)))))+0) := by
  simp only [pe11d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe11d2 : IP := [(16777218,-60)]

theorem ok_pe11d2 : safe pe11d2=true := by decide +kernel

theorem read_pe11d2 (x t c r g : K) :
    Integer.read (place x t c r g) pe11d2=((-60)*(x^2*(t^0*(c^0*(r^0*(g^1*1)))))+0) := by
  simp only [pe11d2,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pa12d0 : IP := [(16777216,3840),(33554432,-480),(50331648,12)]

theorem ok_pa12d0 : safe pa12d0=true := by decide +kernel

theorem read_pa12d0 (x t c r g : K) :
    Integer.read (place x t c r g) pa12d0=((3840)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-480)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+((12)*(x^0*(t^0*(c^0*(r^0*(g^3*1)))))+0))) := by
  simp only [pa12d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pa12d1 : IP := [(16777217,5760),(17039361,96),(33554433,-480),(50331649,8)]

theorem ok_pa12d1 : safe pa12d1=true := by decide +kernel

theorem read_pa12d1 (x t c r g : K) :
    Integer.read (place x t c r g) pa12d1=((5760)*(x^1*(t^0*(c^0*(r^0*(g^1*1)))))+((96)*(x^1*(t^0*(c^0*(r^1*(g^1*1)))))+((-480)*(x^1*(t^0*(c^0*(r^0*(g^2*1)))))+((8)*(x^1*(t^0*(c^0*(r^0*(g^3*1)))))+0)))) := by
  simp only [pa12d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pa12d2 : IP := [(16777218,3840),(33554434,-160)]

theorem ok_pa12d2 : safe pa12d2=true := by decide +kernel

theorem read_pa12d2 (x t c r g : K) :
    Integer.read (place x t c r g) pa12d2=((3840)*(x^2*(t^0*(c^0*(r^0*(g^1*1)))))+((-160)*(x^2*(t^0*(c^0*(r^0*(g^2*1)))))+0)) := by
  simp only [pa12d2,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pa12d3 : IP := [(16777219,768)]

theorem ok_pa12d3 : safe pa12d3=true := by decide +kernel

theorem read_pa12d3 (x t c r g : K) :
    Integer.read (place x t c r g) pa12d3=((768)*(x^3*(t^0*(c^0*(r^0*(g^1*1)))))+0) := by
  simp only [pa12d3,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf12d0 : IP := [(0,720),(16777216,-240),(33554432,12)]

theorem ok_pf12d0 : safe pf12d0=true := by decide +kernel

theorem read_pf12d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf12d0=((720)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-240)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((12)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+0))) := by
  simp only [pf12d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf12d1 : IP := [(1,1080),(262145,18),(16777217,-240),(33554433,8)]

theorem ok_pf12d1 : safe pf12d1=true := by decide +kernel

theorem read_pf12d1 (x t c r g : K) :
    Integer.read (place x t c r g) pf12d1=((1080)*(x^1*(t^0*(c^0*(r^0*(g^0*1)))))+((18)*(x^1*(t^0*(c^0*(r^1*(g^0*1)))))+((-240)*(x^1*(t^0*(c^0*(r^0*(g^1*1)))))+((8)*(x^1*(t^0*(c^0*(r^0*(g^2*1)))))+0)))) := by
  simp only [pf12d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf12d2 : IP := [(2,720),(16777218,-80)]

theorem ok_pf12d2 : safe pf12d2=true := by decide +kernel

theorem read_pf12d2 (x t c r g : K) :
    Integer.read (place x t c r g) pf12d2=((720)*(x^2*(t^0*(c^0*(r^0*(g^0*1)))))+((-80)*(x^2*(t^0*(c^0*(r^0*(g^1*1)))))+0)) := by
  simp only [pf12d2,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf12d3 : IP := [(3,144)]

theorem ok_pf12d3 : safe pf12d3=true := by decide +kernel

theorem read_pf12d3 (x t c r g : K) :
    Integer.read (place x t c r g) pf12d3=((144)*(x^3*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [pf12d3,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ps12d1 : IP := [(16777217,30)]

theorem ok_ps12d1 : safe ps12d1=true := by decide +kernel

theorem read_ps12d1 (x t c r g : K) :
    Integer.read (place x t c r g) ps12d1=((30)*(x^1*(t^0*(c^0*(r^0*(g^1*1)))))+0) := by
  simp only [ps12d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph12d0 : IP := [(0,-240),(16777216,22)]

theorem ok_ph12d0 : safe ph12d0=true := by decide +kernel

theorem read_ph12d0 (x t c r g : K) :
    Integer.read (place x t c r g) ph12d0=((-240)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((22)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+0)) := by
  simp only [ph12d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph12d1 : IP := [(1,-480),(262145,-6),(16777217,30)]

theorem ok_ph12d1 : safe ph12d1=true := by decide +kernel

theorem read_ph12d1 (x t c r g : K) :
    Integer.read (place x t c r g) ph12d1=((-480)*(x^1*(t^0*(c^0*(r^0*(g^0*1)))))+((-6)*(x^1*(t^0*(c^0*(r^1*(g^0*1)))))+((30)*(x^1*(t^0*(c^0*(r^0*(g^1*1)))))+0))) := by
  simp only [ph12d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph12d2 : IP := [(2,-420),(262146,-3),(16777218,15)]

theorem ok_ph12d2 : safe ph12d2=true := by decide +kernel

theorem read_ph12d2 (x t c r g : K) :
    Integer.read (place x t c r g) ph12d2=((-420)*(x^2*(t^0*(c^0*(r^0*(g^0*1)))))+((-3)*(x^2*(t^0*(c^0*(r^1*(g^0*1)))))+((15)*(x^2*(t^0*(c^0*(r^0*(g^1*1)))))+0))) := by
  simp only [ph12d2,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph12d3 : IP := [(3,-168),(16777219,3)]

theorem ok_ph12d3 : safe ph12d3=true := by decide +kernel

theorem read_ph12d3 (x t c r g : K) :
    Integer.read (place x t c r g) ph12d3=((-168)*(x^3*(t^0*(c^0*(r^0*(g^0*1)))))+((3)*(x^3*(t^0*(c^0*(r^0*(g^1*1)))))+0)) := by
  simp only [ph12d3,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph12d4 : IP := [(4,-24)]

theorem ok_ph12d4 : safe ph12d4=true := by decide +kernel

theorem read_ph12d4 (x t c r g : K) :
    Integer.read (place x t c r g) ph12d4=((-24)*(x^4*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [ph12d4,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe12d0 : IP := [(0,-4800),(16777216,2520),(33554432,-240),(50331648,6)]

theorem ok_pe12d0 : safe pe12d0=true := by decide +kernel

theorem read_pe12d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe12d0=((-4800)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((2520)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-240)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+((6)*(x^0*(t^0*(c^0*(r^0*(g^3*1)))))+0)))) := by
  simp only [pe12d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe12d1 : IP := [(1,-7200),(262145,-120),(16777217,2400),(33554433,-120)]

theorem ok_pe12d1 : safe pe12d1=true := by decide +kernel

theorem read_pe12d1 (x t c r g : K) :
    Integer.read (place x t c r g) pe12d1=((-7200)*(x^1*(t^0*(c^0*(r^0*(g^0*1)))))+((-120)*(x^1*(t^0*(c^0*(r^1*(g^0*1)))))+((2400)*(x^1*(t^0*(c^0*(r^0*(g^1*1)))))+((-120)*(x^1*(t^0*(c^0*(r^0*(g^2*1)))))+0)))) := by
  simp only [pe12d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe12d2 : IP := [(2,-4800),(16777218,800)]

theorem ok_pe12d2 : safe pe12d2=true := by decide +kernel

theorem read_pe12d2 (x t c r g : K) :
    Integer.read (place x t c r g) pe12d2=((-4800)*(x^2*(t^0*(c^0*(r^0*(g^0*1)))))+((800)*(x^2*(t^0*(c^0*(r^0*(g^1*1)))))+0)) := by
  simp only [pe12d2,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe12d3 : IP := [(3,-960)]

theorem ok_pe12d3 : safe pe12d3=true := by decide +kernel

theorem read_pe12d3 (x t c r g : K) :
    Integer.read (place x t c r g) pe12d3=((-960)*(x^3*(t^0*(c^0*(r^0*(g^0*1)))))+0) := by
  simp only [pe12d3,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pa13d0 : IP := [(0,-4320),(524288,54),(16777216,720),(33554432,-18),(33554496,-18)]

theorem ok_pa13d0 : safe pa13d0=true := by decide +kernel

theorem read_pa13d0 (x t c r g : K) :
    Integer.read (place x t c r g) pa13d0=((-4320)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((54)*(x^0*(t^0*(c^0*(r^2*(g^0*1)))))+((720)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-18)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+((-18)*(x^0*(t^1*(c^0*(r^0*(g^2*1)))))+0))))) := by
  simp only [pa13d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf13d0 : IP := [(0,360),(16777216,-18),(16777280,-18)]

theorem ok_pf13d0 : safe pf13d0=true := by decide +kernel

theorem read_pf13d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf13d0=((360)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-18)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-18)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+0))) := by
  simp only [pf13d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ps13d0 : IP := [(262144,54)]

theorem ok_ps13d0 : safe ps13d0=true := by decide +kernel

theorem read_ps13d0 (x t c r g : K) :
    Integer.read (place x t c r g) ps13d0=((54)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+0) := by
  simp only [ps13d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph13d0 : IP := [(0,-18),(64,27)]

theorem ok_ph13d0 : safe ph13d0=true := by decide +kernel

theorem read_ph13d0 (x t c r g : K) :
    Integer.read (place x t c r g) ph13d0=((-18)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((27)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+0)) := by
  simp only [ph13d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph13d1 : IP := [(1,-18),(4097,-9)]

theorem ok_ph13d1 : safe ph13d1=true := by decide +kernel

theorem read_ph13d1 (x t c r g : K) :
    Integer.read (place x t c r g) ph13d1=((-18)*(x^1*(t^0*(c^0*(r^0*(g^0*1)))))+((-9)*(x^1*(t^0*(c^1*(r^0*(g^0*1)))))+0)) := by
  simp only [ph13d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe13d0 : IP := [(0,-5400),(64,1080),(16777216,540),(50331648,-1)]

theorem ok_pe13d0 : safe pe13d0=true := by decide +kernel

theorem read_pe13d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe13d0=((-5400)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((1080)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((540)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-1)*(x^0*(t^0*(c^0*(r^0*(g^3*1)))))+0)))) := by
  simp only [pe13d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf14d0 : IP := [(0,7),(64,-6),(128,-3)]

theorem ok_pf14d0 : safe pf14d0=true := by decide +kernel

theorem read_pf14d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf14d0=((7)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-6)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((-3)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+0))) := by
  simp only [pf14d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ps14d0 : IP := [(0,12),(4096,6)]

theorem ok_ps14d0 : safe ps14d0=true := by decide +kernel

theorem read_ps14d0 (x t c r g : K) :
    Integer.read (place x t c r g) ps14d0=((12)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((6)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+0)) := by
  simp only [ps14d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe14d0 : IP := [(0,-360),(64,180),(524288,3),(16777216,40),(33554432,-1),(33554496,-1)]

theorem ok_pe14d0 : safe pe14d0=true := by decide +kernel

theorem read_pe14d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe14d0=((-360)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((180)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((3)*(x^0*(t^0*(c^0*(r^2*(g^0*1)))))+((40)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-1)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+((-1)*(x^0*(t^1*(c^0*(r^0*(g^2*1)))))+0)))))) := by
  simp only [pe14d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pa15d0 : IP := [(0,-4608),(64,-2880),(262144,1152),(266240,-144),(524288,-72),(16777216,504),(16777280,1008),(16777344,-216),(17039360,-72),(17039424,-72),(33554432,-16),(33554496,-72),(33558528,-12)]

theorem ok_pa15d0 : safe pa15d0=true := by decide +kernel

theorem read_pa15d0 (x t c r g : K) :
    Integer.read (place x t c r g) pa15d0=((-4608)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-2880)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((1152)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-144)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((-72)*(x^0*(t^0*(c^0*(r^2*(g^0*1)))))+((504)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((1008)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-216)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+((-72)*(x^0*(t^0*(c^0*(r^1*(g^1*1)))))+((-72)*(x^0*(t^1*(c^0*(r^1*(g^1*1)))))+((-16)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+((-72)*(x^0*(t^1*(c^0*(r^0*(g^2*1)))))+((-12)*(x^0*(t^0*(c^1*(r^0*(g^2*1)))))+0))))))))))))) := by
  simp only [pa15d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf15d0 : IP := [(0,252),(64,504),(128,-108),(262144,-36),(262208,-36),(16777216,-16),(16777280,-72),(16781312,-12)]

theorem ok_pf15d0 : safe pf15d0=true := by decide +kernel

theorem read_pf15d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf15d0=((252)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((504)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((-108)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((-36)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-36)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((-16)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-72)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-12)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+0)))))))) := by
  simp only [pf15d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ps15d0 : IP := [(0,576),(4096,-72),(262144,-72),(16777216,-36),(16777280,-36)]

theorem ok_ps15d0 : safe ps15d0=true := by decide +kernel

theorem read_ps15d0 (x t c r g : K) :
    Integer.read (place x t c r g) ps15d0=((576)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-72)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((-72)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-36)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-36)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+0))))) := by
  simp only [ps15d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph15d0 : IP := [(0,6),(64,24),(128,18),(4096,18)]

theorem ok_ph15d0 : safe ph15d0=true := by decide +kernel

theorem read_ph15d0 (x t c r g : K) :
    Integer.read (place x t c r g) ph15d0=((6)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((24)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((18)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((18)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+0)))) := by
  simp only [ph15d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph15d1 : IP := [(1,3),(65,18),(129,9),(4097,12)]

theorem ok_ph15d1 : safe ph15d1=true := by decide +kernel

theorem read_ph15d1 (x t c r g : K) :
    Integer.read (place x t c r g) ph15d1=((3)*(x^1*(t^0*(c^0*(r^0*(g^0*1)))))+((18)*(x^1*(t^1*(c^0*(r^0*(g^0*1)))))+((9)*(x^1*(t^2*(c^0*(r^0*(g^0*1)))))+((12)*(x^1*(t^0*(c^1*(r^0*(g^0*1)))))+0)))) := by
  simp only [ph15d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe15d0 : IP := [(0,-5400),(64,-1440),(128,360),(4096,720),(262144,1080),(524288,-36),(16777280,720),(33554432,84),(33554496,-36),(33816576,-6),(50331648,-4)]

theorem ok_pe15d0 : safe pe15d0=true := by decide +kernel

theorem read_pe15d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe15d0=((-5400)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-1440)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((360)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((720)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((1080)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-36)*(x^0*(t^0*(c^0*(r^2*(g^0*1)))))+((720)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((84)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+((-36)*(x^0*(t^1*(c^0*(r^0*(g^2*1)))))+((-6)*(x^0*(t^0*(c^0*(r^1*(g^2*1)))))+((-4)*(x^0*(t^0*(c^0*(r^0*(g^3*1)))))+0))))))))))) := by
  simp only [pe15d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf16d0 : IP := [(0,-6),(64,-24),(128,-54),(4096,-18),(4160,-18)]

theorem ok_pf16d0 : safe pf16d0=true := by decide +kernel

theorem read_pf16d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf16d0=((-6)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-24)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((-54)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((-18)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((-18)*(x^0*(t^1*(c^1*(r^0*(g^0*1)))))+0))))) := by
  simp only [pf16d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ps16d0 : IP := [(0,-9),(64,-54),(128,-27),(4096,-36)]

theorem ok_ps16d0 : safe ps16d0=true := by decide +kernel

theorem read_ps16d0 (x t c r g : K) :
    Integer.read (place x t c r g) ps16d0=((-9)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-54)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((-27)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((-36)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+0)))) := by
  simp only [ps16d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe16d0 : IP := [(0,-972),(128,540),(4096,540),(262144,288),(266240,-36),(524288,-18),(16777216,126),(16777280,252),(16777344,-54),(17039360,-18),(17039424,-18),(33554432,-4),(33554496,-18),(33558528,-3)]

theorem ok_pe16d0 : safe pe16d0=true := by decide +kernel

theorem read_pe16d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe16d0=((-972)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((540)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((540)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((288)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-36)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((-18)*(x^0*(t^0*(c^0*(r^2*(g^0*1)))))+((126)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((252)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-54)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+((-18)*(x^0*(t^0*(c^0*(r^1*(g^1*1)))))+((-18)*(x^0*(t^1*(c^0*(r^1*(g^1*1)))))+((-4)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+((-18)*(x^0*(t^1*(c^0*(r^0*(g^2*1)))))+((-3)*(x^0*(t^0*(c^1*(r^0*(g^2*1)))))+0)))))))))))))) := by
  simp only [pe16d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pa17d0 : IP := [(0,2880),
    (64,-11520),
    (4096,-3840),
    (262144,-672),
    (262208,1440),
    (266240,384),
    (524288,36),
    (524352,-24),
    (16777216,-480),
    (16777280,1440),
    (16781312,480),
    (17039360,56),
    (17039424,-72),
    (17043456,-16),
    (33554432,20),
    (33554496,-36),
    (33558528,-12)]

theorem ok_pa17d0 : safe pa17d0=true := by decide +kernel

theorem read_pa17d0 (x t c r g : K) :
    Integer.read (place x t c r g) pa17d0=((2880)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-11520)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((-3840)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((-672)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((1440)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((384)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((36)*(x^0*(t^0*(c^0*(r^2*(g^0*1)))))+((-24)*(x^0*(t^1*(c^0*(r^2*(g^0*1)))))+((-480)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((1440)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((480)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+((56)*(x^0*(t^0*(c^0*(r^1*(g^1*1)))))+((-72)*(x^0*(t^1*(c^0*(r^1*(g^1*1)))))+((-16)*(x^0*(t^0*(c^1*(r^1*(g^1*1)))))+((20)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+((-36)*(x^0*(t^1*(c^0*(r^0*(g^2*1)))))+((-12)*(x^0*(t^0*(c^1*(r^0*(g^2*1)))))+0))))))))))))))))) := by
  simp only [pa17d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pf17d0 : IP := [(0,-252),(64,672),(128,-108),(4096,204),(4160,-36),(262144,28),(262208,-36),(266240,-8),(16777216,20),(16777280,-36),(16781312,-12)]

theorem ok_pf17d0 : safe pf17d0=true := by decide +kernel

theorem read_pf17d0 (x t c r g : K) :
    Integer.read (place x t c r g) pf17d0=((-252)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((672)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((-108)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((204)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((-36)*(x^0*(t^1*(c^1*(r^0*(g^0*1)))))+((28)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-36)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((-8)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((20)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-36)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-12)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+0))))))))))) := by
  simp only [pf17d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ps17d0 : IP := [(0,-354),(64,612),(128,-54),(4096,120),(262144,36),(262208,-24),(16777216,28),(16777280,-36),(16781312,-8)]

theorem ok_ps17d0 : safe ps17d0=true := by decide +kernel

theorem read_ps17d0 (x t c r g : K) :
    Integer.read (place x t c r g) ps17d0=((-354)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((612)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((-54)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((120)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((36)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((-24)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((28)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((-36)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-8)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+0))))))))) := by
  simp only [ps17d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph17d0 : IP := [(0,-2),(64,-20),(128,24),(192,2),(4096,-10),(4160,12)]

theorem ok_ph17d0 : safe ph17d0=true := by decide +kernel

theorem read_ph17d0 (x t c r g : K) :
    Integer.read (place x t c r g) ph17d0=((-2)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-20)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((24)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((2)*(x^0*(t^3*(c^0*(r^0*(g^0*1)))))+((-10)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((12)*(x^0*(t^1*(c^1*(r^0*(g^0*1)))))+0)))))) := by
  simp only [ph17d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

def ph17d1 : IP := [(1,-1),(65,-14),(129,9),(4097,-6),(4161,4)]

theorem ok_ph17d1 : safe ph17d1=true := by decide +kernel

theorem read_ph17d1 (x t c r g : K) :
    Integer.read (place x t c r g) ph17d1=((-1)*(x^1*(t^0*(c^0*(r^0*(g^0*1)))))+((-14)*(x^1*(t^1*(c^0*(r^0*(g^0*1)))))+((9)*(x^1*(t^2*(c^0*(r^0*(g^0*1)))))+((-6)*(x^1*(t^0*(c^1*(r^0*(g^0*1)))))+((4)*(x^1*(t^1*(c^1*(r^0*(g^0*1)))))+0))))) := by
  simp only [ph17d1,Integer.read,place_key]
  norm_num [evalMKey_zero]

def pe17d0 : IP := [(0,10320),
    (64,-11760),
    (128,1440),
    (4096,-2280),
    (4160,240),
    (262144,-1680),
    (262208,720),
    (266240,60),
    (524288,60),
    (16777216,-1914),
    (16777280,1332),
    (16777344,-54),
    (16781312,240),
    (17039360,204),
    (17039424,-36),
    (17301504,-4),
    (33554432,112),
    (33554496,-36),
    (33558528,-6),
    (33816576,-6),
    (50331648,-2)]

theorem ok_pe17d0 : safe pe17d0=true := by decide +kernel

theorem read_pe17d0 (x t c r g : K) :
    Integer.read (place x t c r g) pe17d0=((10320)*(x^0*(t^0*(c^0*(r^0*(g^0*1)))))+((-11760)*(x^0*(t^1*(c^0*(r^0*(g^0*1)))))+((1440)*(x^0*(t^2*(c^0*(r^0*(g^0*1)))))+((-2280)*(x^0*(t^0*(c^1*(r^0*(g^0*1)))))+((240)*(x^0*(t^1*(c^1*(r^0*(g^0*1)))))+((-1680)*(x^0*(t^0*(c^0*(r^1*(g^0*1)))))+((720)*(x^0*(t^1*(c^0*(r^1*(g^0*1)))))+((60)*(x^0*(t^0*(c^1*(r^1*(g^0*1)))))+((60)*(x^0*(t^0*(c^0*(r^2*(g^0*1)))))+((-1914)*(x^0*(t^0*(c^0*(r^0*(g^1*1)))))+((1332)*(x^0*(t^1*(c^0*(r^0*(g^1*1)))))+((-54)*(x^0*(t^2*(c^0*(r^0*(g^1*1)))))+((240)*(x^0*(t^0*(c^1*(r^0*(g^1*1)))))+((204)*(x^0*(t^0*(c^0*(r^1*(g^1*1)))))+((-36)*(x^0*(t^1*(c^0*(r^1*(g^1*1)))))+((-4)*(x^0*(t^0*(c^0*(r^2*(g^1*1)))))+((112)*(x^0*(t^0*(c^0*(r^0*(g^2*1)))))+((-36)*(x^0*(t^1*(c^0*(r^0*(g^2*1)))))+((-6)*(x^0*(t^0*(c^1*(r^0*(g^2*1)))))+((-6)*(x^0*(t^0*(c^0*(r^1*(g^2*1)))))+((-2)*(x^0*(t^0*(c^0*(r^0*(g^3*1)))))+0))))))))))))))))))))) := by
  simp only [pe17d0,Integer.read,place_key]
  norm_num [evalMKey_zero]

#print axioms ok_pa0d0
#print axioms read_pa0d0
#print axioms ok_pf1d0
#print axioms read_pf1d0
#print axioms ok_ps2d0
#print axioms read_ps2d0
#print axioms ok_ph3d0
#print axioms read_ph3d0
#print axioms ok_pe4d0
#print axioms read_pe4d0
#print axioms ok_pa5d0
#print axioms read_pa5d0
#print axioms ok_pf6d0
#print axioms read_pf6d0
#print axioms ok_ps7d0
#print axioms read_ps7d0
#print axioms ok_ph8d0
#print axioms read_ph8d0
#print axioms ok_pe9d0
#print axioms read_pe9d0
#print axioms ok_pa10d0
#print axioms read_pa10d0
#print axioms ok_pf10d0
#print axioms read_pf10d0
#print axioms ok_ph10d0
#print axioms read_ph10d0
#print axioms ok_ph10d1
#print axioms read_ph10d1
#print axioms ok_ph10d2
#print axioms read_ph10d2
#print axioms ok_pe10d0
#print axioms read_pe10d0
#print axioms ok_pe10d1
#print axioms read_pe10d1
#print axioms ok_pf11d0
#print axioms read_pf11d0
#print axioms ok_pf11d1
#print axioms read_pf11d1
#print axioms ok_pf11d2
#print axioms read_pf11d2
#print axioms ok_pf11d3
#print axioms read_pf11d3
#print axioms ok_ps11d1
#print axioms read_ps11d1
#print axioms ok_pe11d0
#print axioms read_pe11d0
#print axioms ok_pe11d1
#print axioms read_pe11d1
#print axioms ok_pe11d2
#print axioms read_pe11d2
#print axioms ok_pa12d0
#print axioms read_pa12d0
#print axioms ok_pa12d1
#print axioms read_pa12d1
#print axioms ok_pa12d2
#print axioms read_pa12d2
#print axioms ok_pa12d3
#print axioms read_pa12d3
#print axioms ok_pf12d0
#print axioms read_pf12d0
#print axioms ok_pf12d1
#print axioms read_pf12d1
#print axioms ok_pf12d2
#print axioms read_pf12d2
#print axioms ok_pf12d3
#print axioms read_pf12d3
#print axioms ok_ps12d1
#print axioms read_ps12d1
#print axioms ok_ph12d0
#print axioms read_ph12d0
#print axioms ok_ph12d1
#print axioms read_ph12d1
#print axioms ok_ph12d2
#print axioms read_ph12d2
#print axioms ok_ph12d3
#print axioms read_ph12d3
#print axioms ok_ph12d4
#print axioms read_ph12d4
#print axioms ok_pe12d0
#print axioms read_pe12d0
#print axioms ok_pe12d1
#print axioms read_pe12d1
#print axioms ok_pe12d2
#print axioms read_pe12d2
#print axioms ok_pe12d3
#print axioms read_pe12d3
#print axioms ok_pa13d0
#print axioms read_pa13d0
#print axioms ok_pf13d0
#print axioms read_pf13d0
#print axioms ok_ps13d0
#print axioms read_ps13d0
#print axioms ok_ph13d0
#print axioms read_ph13d0
#print axioms ok_ph13d1
#print axioms read_ph13d1
#print axioms ok_pe13d0
#print axioms read_pe13d0
#print axioms ok_pf14d0
#print axioms read_pf14d0
#print axioms ok_ps14d0
#print axioms read_ps14d0
#print axioms ok_pe14d0
#print axioms read_pe14d0
#print axioms ok_pa15d0
#print axioms read_pa15d0
#print axioms ok_pf15d0
#print axioms read_pf15d0
#print axioms ok_ps15d0
#print axioms read_ps15d0
#print axioms ok_ph15d0
#print axioms read_ph15d0
#print axioms ok_ph15d1
#print axioms read_ph15d1
#print axioms ok_pe15d0
#print axioms read_pe15d0
#print axioms ok_pf16d0
#print axioms read_pf16d0
#print axioms ok_ps16d0
#print axioms read_ps16d0
#print axioms ok_pe16d0
#print axioms read_pe16d0
#print axioms ok_pa17d0
#print axioms read_pa17d0
#print axioms ok_pf17d0
#print axioms read_pf17d0
#print axioms ok_ps17d0
#print axioms read_ps17d0
#print axioms ok_ph17d0
#print axioms read_ph17d0
#print axioms ok_ph17d1
#print axioms read_ph17d1
#print axioms ok_pe17d0
#print axioms read_pe17d0
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Residual.Rank.HP
