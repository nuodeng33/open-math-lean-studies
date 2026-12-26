module

public import Ch6Upper.Plane56Dual

@[expose] public section
set_option maxRecDepth 200000
set_option maxHeartbeats 4000000

namespace Ch6Upper.Plane56
open Ch6Upper.Dyadic224

def weights : List Int := List.replicate 55 1
def invNum : Int := 128 * U224
def stepNum : Int := (2 : Int) ^ 372
def errNum : Int := (2 : Int) ^ 444

end Ch6Upper.Plane56
