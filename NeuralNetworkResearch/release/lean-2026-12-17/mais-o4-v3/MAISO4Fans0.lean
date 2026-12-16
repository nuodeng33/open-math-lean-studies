import MAISO4Certificates8
import MAISO4Subdivision
namespace MAIS.O4.Dense.Pack
set_option Elab.async false
theorem branch0 : Cone.Positive ⟨⟨8,4,5,4⟩,⟨5,3,2,3⟩,⟨3,1,1,1⟩,⟨1,0,0,1⟩⟩ :=
  splitC 2 3 1 1 1 leaf1 leaf2 (by decide +kernel)
theorem branch1 : Cone.Positive ⟨⟨2,4,5,4⟩,⟨1,3,2,3⟩,⟨1,1,1,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 0 3 2 1 1 leaf0 branch0 (by decide +kernel)
theorem branch2 : Cone.Positive ⟨⟨5,4,10,4⟩,⟨2,3,5,3⟩,⟨1,1,1,1⟩,⟨0,0,1,1⟩⟩ :=
  splitC 0 3 1 1 1 leaf4 leaf5 (by decide +kernel)
theorem branch3 : Cone.Positive ⟨⟨5,4,3,4⟩,⟨2,3,1,3⟩,⟨1,1,0,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 2 3 2 1 1 leaf3 branch2 (by decide +kernel)
theorem branch4 : Cone.Positive ⟨⟨2,4,3,4⟩,⟨1,3,1,3⟩,⟨1,1,0,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 0 2 1 1 1 branch1 branch3 (by decide +kernel)
theorem branch5 : Cone.Positive ⟨⟨4,5,3,4⟩,⟨3,3,1,3⟩,⟨1,0,0,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 2 3 2 1 1 leaf7 leaf8 (by decide +kernel)
theorem branch6 : Cone.Positive ⟨⟨4,1,3,4⟩,⟨3,1,1,3⟩,⟨1,0,0,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 1 2 2 1 1 leaf6 branch5 (by decide +kernel)
theorem branch7 : Cone.Positive ⟨⟨2,1,3,4⟩,⟨1,1,1,3⟩,⟨1,0,0,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 0 1 1 2 1 branch4 branch6 (by decide +kernel)
theorem branch8 : Cone.Positive ⟨⟨8,4,5,5⟩,⟨5,3,2,2⟩,⟨3,1,1,1⟩,⟨1,1,0,1⟩⟩ :=
  splitC 1 2 1 1 1 leaf10 leaf11 (by decide +kernel)
theorem branch9 : Cone.Positive ⟨⟨2,4,5,5⟩,⟨1,3,2,2⟩,⟨1,1,1,1⟩,⟨0,1,0,1⟩⟩ :=
  splitC 0 1 2 1 1 leaf9 branch8 (by decide +kernel)
theorem branch10 : Cone.Positive ⟨⟨5,4,10,5⟩,⟨2,3,5,2⟩,⟨1,1,1,1⟩,⟨0,1,1,1⟩⟩ :=
  splitC 0 1 1 1 1 leaf12 leaf13 (by decide +kernel)
theorem branch11 : Cone.Positive ⟨⟨5,4,3,5⟩,⟨2,3,1,2⟩,⟨1,1,0,1⟩,⟨0,1,0,1⟩⟩ :=
  splitC 1 2 1 2 1 branch10 leaf14 (by decide +kernel)
theorem branch12 : Cone.Positive ⟨⟨2,4,3,5⟩,⟨1,3,1,2⟩,⟨1,1,0,1⟩,⟨0,1,0,1⟩⟩ :=
  splitC 0 2 1 1 1 branch9 branch11 (by decide +kernel)
theorem branch13 : Cone.Positive ⟨⟨2,4,5,4⟩,⟨1,3,2,2⟩,⟨1,1,1,2⟩,⟨0,1,1,1⟩⟩ :=
  splitC 0 1 2 1 1 leaf15 leaf16 (by decide +kernel)
theorem branch14 : Cone.Positive ⟨⟨17,16,9,16⟩,⟨8,9,4,9⟩,⟨7,7,3,7⟩,⟨4,4,2,5⟩⟩ :=
  splitC 2 3 2 1 1 leaf18 leaf19 (by decide +kernel)
theorem branch15 : Cone.Positive ⟨⟨4,16,9,16⟩,⟨2,9,4,9⟩,⟨2,7,3,7⟩,⟨1,4,2,5⟩⟩ :=
  splitC 0 2 2 1 1 leaf17 branch14 (by decide +kernel)
theorem branch16 : Cone.Positive ⟨⟨16,17,9,16⟩,⟨9,9,4,9⟩,⟨7,6,3,7⟩,⟨4,4,2,5⟩⟩ :=
  splitC 2 3 2 1 1 leaf21 leaf22 (by decide +kernel)
theorem branch17 : Cone.Positive ⟨⟨16,8,9,16⟩,⟨9,5,4,9⟩,⟨7,3,3,7⟩,⟨4,2,2,5⟩⟩ :=
  splitC 1 2 1 1 1 leaf20 branch16 (by decide +kernel)
theorem branch18 : Cone.Positive ⟨⟨4,8,9,16⟩,⟨2,5,4,9⟩,⟨2,3,3,7⟩,⟨1,2,2,5⟩⟩ :=
  splitC 0 1 2 1 1 branch15 branch17 (by decide +kernel)
theorem branch19 : Cone.Positive ⟨⟨34,17,9,17⟩,⟨17,9,4,9⟩,⟨13,6,3,6⟩,⟨9,4,2,5⟩⟩ :=
  splitC 2 3 2 1 1 leaf25 leaf26 (by decide +kernel)
theorem branch20 : Cone.Positive ⟨⟨16,17,9,17⟩,⟨9,9,4,9⟩,⟨7,6,3,6⟩,⟨5,4,2,5⟩⟩ :=
  splitC 0 2 1 2 1 leaf24 branch19 (by decide +kernel)
theorem branch21 : Cone.Positive ⟨⟨16,8,9,17⟩,⟨9,5,4,9⟩,⟨7,3,3,6⟩,⟨5,2,2,5⟩⟩ :=
  splitC 1 2 1 1 1 leaf23 branch20 (by decide +kernel)
theorem branch22 : Cone.Positive ⟨⟨16,8,9,8⟩,⟨9,5,4,5⟩,⟨7,3,3,3⟩,⟨5,2,2,3⟩⟩ :=
  splitC 2 3 1 1 1 branch21 leaf27 (by decide +kernel)
theorem branch23 : Cone.Positive ⟨⟨4,8,9,8⟩,⟨2,5,4,5⟩,⟨2,3,3,3⟩,⟨1,2,2,3⟩⟩ :=
  splitC 0 3 2 1 1 branch18 branch22 (by decide +kernel)
theorem branch24 : Cone.Positive ⟨⟨9,17,36,17⟩,⟨4,9,17,9⟩,⟨3,6,11,6⟩,⟨2,4,9,5⟩⟩ :=
  splitC 0 3 2 1 1 leaf29 leaf30 (by decide +kernel)
theorem branch25 : Cone.Positive ⟨⟨9,17,18,17⟩,⟨4,9,9,9⟩,⟨3,6,5,6⟩,⟨2,4,5,5⟩⟩ :=
  splitC 0 2 2 1 1 branch24 leaf31 (by decide +kernel)
theorem branch26 : Cone.Positive ⟨⟨9,8,18,17⟩,⟨4,5,9,9⟩,⟨3,3,5,6⟩,⟨2,2,5,5⟩⟩ :=
  splitC 0 1 1 1 1 branch25 leaf32 (by decide +kernel)
theorem branch27 : Cone.Positive ⟨⟨9,8,18,8⟩,⟨4,5,9,5⟩,⟨3,3,5,3⟩,⟨2,2,5,3⟩⟩ :=
  splitC 0 3 1 1 1 branch26 leaf33 (by decide +kernel)
theorem branch28 : Cone.Positive ⟨⟨9,8,5,8⟩,⟨4,5,2,5⟩,⟨3,3,1,3⟩,⟨2,2,1,3⟩⟩ :=
  splitC 2 3 2 1 1 leaf28 branch27 (by decide +kernel)
theorem branch29 : Cone.Positive ⟨⟨4,8,5,8⟩,⟨2,5,2,5⟩,⟨2,3,1,3⟩,⟨1,2,1,3⟩⟩ :=
  splitC 0 2 1 1 1 branch23 branch28 (by decide +kernel)
theorem branch30 : Cone.Positive ⟨⟨8,9,5,8⟩,⟨5,5,2,5⟩,⟨3,2,1,3⟩,⟨2,2,1,3⟩⟩ :=
  splitC 2 3 2 1 1 leaf35 leaf36 (by decide +kernel)
theorem branch31 : Cone.Positive ⟨⟨8,4,5,8⟩,⟨5,3,2,5⟩,⟨3,1,1,3⟩,⟨2,1,1,3⟩⟩ :=
  splitC 1 2 1 1 1 leaf34 branch30 (by decide +kernel)
theorem branch32 : Cone.Positive ⟨⟨4,4,5,8⟩,⟨2,3,2,5⟩,⟨2,1,1,3⟩,⟨1,1,1,3⟩⟩ :=
  splitC 0 1 1 1 1 branch29 branch31 (by decide +kernel)
theorem branch33 : Cone.Positive ⟨⟨33,66,17,17⟩,⟨16,33,8,8⟩,⟨15,29,7,7⟩,⟨9,17,4,5⟩⟩ :=
  splitC 2 3 1 1 1 leaf39 leaf40 (by decide +kernel)
theorem branch34 : Cone.Positive ⟨⟨33,32,17,17⟩,⟨16,17,8,8⟩,⟨15,15,7,7⟩,⟨9,9,4,5⟩⟩ :=
  splitC 1 2 1 2 1 leaf38 branch33 (by decide +kernel)
theorem branch35 : Cone.Positive ⟨⟨4,32,17,17⟩,⟨2,17,8,8⟩,⟨2,15,7,7⟩,⟨1,9,4,5⟩⟩ :=
  splitC 0 3 4 1 1 leaf37 branch34 (by decide +kernel)
theorem branch36 : Cone.Positive ⟨⟨66,33,17,17⟩,⟨33,17,8,8⟩,⟨29,14,7,7⟩,⟨17,9,4,5⟩⟩ :=
  splitC 2 3 1 1 1 leaf43 leaf44 (by decide +kernel)
theorem branch37 : Cone.Positive ⟨⟨32,33,17,17⟩,⟨17,17,8,8⟩,⟨15,14,7,7⟩,⟨9,9,4,5⟩⟩ :=
  splitC 0 2 1 2 1 leaf42 branch36 (by decide +kernel)
theorem branch38 : Cone.Positive ⟨⟨32,16,17,17⟩,⟨17,9,8,8⟩,⟨15,7,7,7⟩,⟨9,5,4,5⟩⟩ :=
  splitC 1 2 1 1 1 leaf41 branch37 (by decide +kernel)
theorem branch39 : Cone.Positive ⟨⟨4,16,17,17⟩,⟨2,9,8,8⟩,⟨2,7,7,7⟩,⟨1,5,4,5⟩⟩ :=
  splitC 0 1 4 1 1 branch35 branch38 (by decide +kernel)
theorem branch40 : Cone.Positive ⟨⟨17,33,34,17⟩,⟨8,17,17,8⟩,⟨7,14,13,7⟩,⟨4,9,9,5⟩⟩ :=
  splitC 0 3 1 1 1 leaf45 leaf46 (by decide +kernel)
theorem branch41 : Cone.Positive ⟨⟨17,16,34,17⟩,⟨8,9,17,8⟩,⟨7,7,13,7⟩,⟨4,5,9,5⟩⟩ :=
  splitC 0 1 1 1 1 branch40 leaf47 (by decide +kernel)
theorem branch42 : Cone.Positive ⟨⟨17,34,35,17⟩,⟨8,17,16,8⟩,⟨7,13,13,7⟩,⟨4,9,9,5⟩⟩ :=
  splitC 0 3 1 1 1 leaf49 leaf50 (by decide +kernel)
theorem branch43 : Cone.Positive ⟨⟨17,34,9,17⟩,⟨8,17,4,8⟩,⟨7,13,3,7⟩,⟨4,9,2,5⟩⟩ :=
  splitC 2 3 2 1 1 leaf48 branch42 (by decide +kernel)
theorem branch44 : Cone.Positive ⟨⟨17,16,9,17⟩,⟨8,9,4,8⟩,⟨7,7,3,7⟩,⟨4,5,2,5⟩⟩ :=
  splitC 1 2 1 2 1 branch41 branch43 (by decide +kernel)
theorem branch45 : Cone.Positive ⟨⟨4,16,9,17⟩,⟨2,9,4,8⟩,⟨2,7,3,7⟩,⟨1,5,2,5⟩⟩ :=
  splitC 0 2 2 1 1 branch39 branch44 (by decide +kernel)
theorem branch46 : Cone.Positive ⟨⟨35,70,9,18⟩,⟨16,33,4,8⟩,⟨13,25,3,6⟩,⟨9,17,2,5⟩⟩ :=
  splitC 2 3 2 1 1 leaf54 leaf55 (by decide +kernel)
theorem branch47 : Cone.Positive ⟨⟨35,34,9,18⟩,⟨16,17,4,8⟩,⟨13,13,3,6⟩,⟨9,9,2,5⟩⟩ :=
  splitC 1 2 1 4 1 leaf53 branch46 (by decide +kernel)
theorem branch48 : Cone.Positive ⟨⟨17,34,9,18⟩,⟨8,17,4,8⟩,⟨7,13,3,6⟩,⟨5,9,2,5⟩⟩ :=
  splitC 0 2 1 2 1 leaf52 branch47 (by decide +kernel)
theorem branch49 : Cone.Positive ⟨⟨17,34,9,9⟩,⟨8,17,4,4⟩,⟨7,13,3,3⟩,⟨5,9,2,3⟩⟩ :=
  splitC 2 3 1 1 1 branch48 leaf56 (by decide +kernel)
theorem branch50 : Cone.Positive ⟨⟨17,16,9,9⟩,⟨8,9,4,4⟩,⟨7,7,3,3⟩,⟨5,5,2,3⟩⟩ :=
  splitC 1 2 1 2 1 leaf51 branch49 (by decide +kernel)
theorem branch51 : Cone.Positive ⟨⟨4,16,9,9⟩,⟨2,9,4,4⟩,⟨2,7,3,3⟩,⟨1,5,2,3⟩⟩ :=
  splitC 0 3 2 1 1 branch45 branch50 (by decide +kernel)
theorem branch52 : Cone.Positive ⟨⟨70,35,9,18⟩,⟨33,17,4,8⟩,⟨25,12,3,6⟩,⟨17,9,2,5⟩⟩ :=
  splitC 2 3 2 1 1 leaf61 leaf62 (by decide +kernel)
theorem branch53 : Cone.Positive ⟨⟨34,35,9,18⟩,⟨17,17,4,8⟩,⟨13,12,3,6⟩,⟨9,9,2,5⟩⟩ :=
  splitC 0 2 1 4 1 leaf60 branch52 (by decide +kernel)
theorem branch54 : Cone.Positive ⟨⟨34,17,9,18⟩,⟨17,9,4,8⟩,⟨13,6,3,6⟩,⟨9,5,2,5⟩⟩ :=
  splitC 1 2 1 2 1 leaf59 branch53 (by decide +kernel)
theorem branch55 : Cone.Positive ⟨⟨34,17,9,9⟩,⟨17,9,4,4⟩,⟨13,6,3,3⟩,⟨9,5,2,3⟩⟩ :=
  splitC 2 3 1 1 1 branch54 leaf63 (by decide +kernel)
theorem branch56 : Cone.Positive ⟨⟨16,17,9,9⟩,⟨9,9,4,4⟩,⟨7,6,3,3⟩,⟨5,5,2,3⟩⟩ :=
  splitC 0 2 1 2 1 leaf58 branch55 (by decide +kernel)
theorem branch57 : Cone.Positive ⟨⟨16,8,9,9⟩,⟨9,5,4,4⟩,⟨7,3,3,3⟩,⟨5,3,2,3⟩⟩ :=
  splitC 1 2 1 1 1 leaf57 branch56 (by decide +kernel)
theorem branch58 : Cone.Positive ⟨⟨4,8,9,9⟩,⟨2,5,4,4⟩,⟨2,3,3,3⟩,⟨1,3,2,3⟩⟩ :=
  splitC 0 1 2 1 1 branch51 branch57 (by decide +kernel)
theorem branch59 : Cone.Positive ⟨⟨9,35,36,18⟩,⟨4,17,17,8⟩,⟨3,12,11,6⟩,⟨2,9,9,5⟩⟩ :=
  splitC 0 3 2 1 1 leaf64 leaf65 (by decide +kernel)
theorem branch60 : Cone.Positive ⟨⟨9,35,18,18⟩,⟨4,17,9,8⟩,⟨3,12,5,6⟩,⟨2,9,5,5⟩⟩ :=
  splitC 0 2 2 1 1 branch59 leaf66 (by decide +kernel)
theorem branch61 : Cone.Positive ⟨⟨9,17,18,18⟩,⟨4,9,9,8⟩,⟨3,6,5,6⟩,⟨2,5,5,5⟩⟩ :=
  splitC 0 1 2 1 1 branch60 leaf67 (by decide +kernel)
theorem branch62 : Cone.Positive ⟨⟨9,17,18,9⟩,⟨4,9,9,4⟩,⟨3,6,5,3⟩,⟨2,5,5,3⟩⟩ :=
  splitC 0 3 1 1 1 branch61 leaf68 (by decide +kernel)
theorem branch63 : Cone.Positive ⟨⟨9,8,18,9⟩,⟨4,5,9,4⟩,⟨3,3,5,3⟩,⟨2,3,5,3⟩⟩ :=
  splitC 0 1 1 1 1 branch62 leaf69 (by decide +kernel)
theorem branch64 : Cone.Positive ⟨⟨9,36,19,19⟩,⟨4,17,8,8⟩,⟨3,11,5,5⟩,⟨2,9,4,5⟩⟩ :=
  splitC 0 3 2 1 1 leaf70 leaf71 (by decide +kernel)
theorem branch65 : Cone.Positive ⟨⟨9,18,19,19⟩,⟨4,9,8,8⟩,⟨3,5,5,5⟩,⟨2,5,4,5⟩⟩ :=
  splitC 0 1 2 1 1 branch64 leaf72 (by decide +kernel)
theorem branch66 : Cone.Positive ⟨⟨9,18,5,19⟩,⟨4,9,2,8⟩,⟨3,5,1,5⟩,⟨2,5,1,5⟩⟩ :=
  splitC 0 2 1 2 1 branch65 leaf73 (by decide +kernel)
theorem branch67 : Cone.Positive ⟨⟨9,36,37,18⟩,⟨4,17,16,8⟩,⟨3,11,11,6⟩,⟨2,9,9,5⟩⟩ :=
  splitC 0 3 2 1 1 leaf74 leaf75 (by decide +kernel)
theorem branch68 : Cone.Positive ⟨⟨9,36,19,18⟩,⟨4,17,8,8⟩,⟨3,11,5,6⟩,⟨2,9,5,5⟩⟩ :=
  splitC 0 2 2 1 1 branch67 leaf76 (by decide +kernel)
theorem branch69 : Cone.Positive ⟨⟨9,18,19,18⟩,⟨4,9,8,8⟩,⟨3,5,5,6⟩,⟨2,5,5,5⟩⟩ :=
  splitC 0 1 2 1 1 branch68 leaf77 (by decide +kernel)
theorem branch70 : Cone.Positive ⟨⟨9,18,19,9⟩,⟨4,9,8,4⟩,⟨3,5,5,3⟩,⟨2,5,5,3⟩⟩ :=
  splitC 0 3 1 1 1 branch69 leaf78 (by decide +kernel)
theorem branch71 : Cone.Positive ⟨⟨9,18,5,9⟩,⟨4,9,2,4⟩,⟨3,5,1,3⟩,⟨2,5,1,3⟩⟩ :=
  splitC 2 3 2 1 1 branch66 branch70 (by decide +kernel)
theorem branch72 : Cone.Positive ⟨⟨9,8,5,9⟩,⟨4,5,2,4⟩,⟨3,3,1,3⟩,⟨2,3,1,3⟩⟩ :=
  splitC 1 2 1 2 1 branch63 branch71 (by decide +kernel)
theorem branch73 : Cone.Positive ⟨⟨4,8,5,9⟩,⟨2,5,2,4⟩,⟨2,3,1,3⟩,⟨1,3,1,3⟩⟩ :=
  splitC 0 2 1 1 1 branch58 branch72 (by decide +kernel)
theorem branch74 : Cone.Positive ⟨⟨4,8,9,2⟩,⟨2,5,4,1⟩,⟨2,3,3,1⟩,⟨1,3,3,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf79 leaf80 (by decide +kernel)
theorem branch75 : Cone.Positive ⟨⟨4,8,5,2⟩,⟨2,5,2,1⟩,⟨2,3,1,1⟩,⟨1,3,1,1⟩⟩ :=
  splitC 2 3 1 2 1 branch73 branch74 (by decide +kernel)
theorem branch76 : Cone.Positive ⟨⟨4,4,5,2⟩,⟨2,3,2,1⟩,⟨2,1,1,1⟩,⟨1,1,1,1⟩⟩ :=
  splitC 1 3 1 2 1 branch32 branch75 (by decide +kernel)
theorem branch77 : Cone.Positive ⟨⟨2,4,5,2⟩,⟨1,3,2,1⟩,⟨1,1,1,1⟩,⟨0,1,1,1⟩⟩ :=
  splitC 0 3 1 1 1 branch13 branch76 (by decide +kernel)
theorem branch78 : Cone.Positive ⟨⟨2,4,3,2⟩,⟨1,3,1,1⟩,⟨1,1,0,1⟩,⟨0,1,0,1⟩⟩ :=
  splitC 2 3 1 1 1 branch12 branch77 (by decide +kernel)
theorem branch79 : Cone.Positive ⟨⟨2,1,3,2⟩,⟨1,1,1,1⟩,⟨1,0,0,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 1 3 2 1 1 branch7 branch78 (by decide +kernel)
theorem branch80 : Cone.Positive ⟨⟨138,69,70,70⟩,⟨59,30,29,29⟩,⟨59,29,29,29⟩,⟨35,18,17,19⟩⟩ :=
  splitC 2 3 1 1 2 leaf88 leaf89 (by decide +kernel)
theorem branch81 : Cone.Positive ⟨⟨34,69,70,70⟩,⟨15,30,29,29⟩,⟨15,29,29,29⟩,⟨9,18,17,19⟩⟩ :=
  splitC 0 2 2 1 1 leaf87 branch80 (by decide +kernel)
theorem branch82 : Cone.Positive ⟨⟨69,35,70,70⟩,⟨30,15,29,29⟩,⟨29,14,29,29⟩,⟨18,9,17,19⟩⟩ :=
  splitC 2 3 1 1 2 leaf90 leaf91 (by decide +kernel)
theorem branch83 : Cone.Positive ⟨⟨34,35,70,70⟩,⟨15,15,29,29⟩,⟨15,14,29,29⟩,⟨9,9,17,19⟩⟩ :=
  splitC 0 1 1 1 1 branch81 branch82 (by decide +kernel)
theorem branch84 : Cone.Positive ⟨⟨70,35,70,142⟩,⟨29,15,29,57⟩,⟨29,14,29,57⟩,⟨19,9,17,37⟩⟩ :=
  splitC 0 2 1 1 2 leaf92 leaf93 (by decide +kernel)
theorem branch85 : Cone.Positive ⟨⟨70,35,70,18⟩,⟨29,15,29,7⟩,⟨29,14,29,7⟩,⟨19,9,17,5⟩⟩ :=
  splitC 2 3 1 4 1 branch84 leaf94 (by decide +kernel)
theorem branch86 : Cone.Positive ⟨⟨34,35,70,18⟩,⟨15,15,29,7⟩,⟨15,14,29,7⟩,⟨9,9,17,5⟩⟩ :=
  splitC 0 3 1 2 1 branch83 branch85 (by decide +kernel)
theorem branch87 : Cone.Positive ⟨⟨34,17,70,18⟩,⟨15,8,29,7⟩,⟨15,7,29,7⟩,⟨9,4,17,5⟩⟩ :=
  splitC 1 3 1 1 1 leaf86 branch86 (by decide +kernel)
theorem branch88 : Cone.Positive ⟨⟨34,17,34,18⟩,⟨15,8,15,7⟩,⟨15,7,15,7⟩,⟨9,4,7,5⟩⟩ :=
  splitC 2 3 1 2 1 leaf85 branch87 (by decide +kernel)
theorem branch89 : Cone.Positive ⟨⟨4,17,34,18⟩,⟨2,8,15,7⟩,⟨2,7,15,7⟩,⟨1,4,7,5⟩⟩ :=
  splitC 0 3 4 1 1 leaf84 branch88 (by decide +kernel)
theorem branch90 : Cone.Positive ⟨⟨70,35,36,18⟩,⟨29,15,14,7⟩,⟨29,14,14,7⟩,⟨17,9,9,5⟩⟩ :=
  splitC 0 3 1 4 1 leaf99 leaf100 (by decide +kernel)
theorem branch91 : Cone.Positive ⟨⟨70,35,18,18⟩,⟨29,15,7,7⟩,⟨29,14,7,7⟩,⟨17,9,4,5⟩⟩ :=
  splitC 2 3 1 1 1 leaf98 branch90 (by decide +kernel)
theorem branch92 : Cone.Positive ⟨⟨70,17,18,18⟩,⟨29,8,7,7⟩,⟨29,7,7,7⟩,⟨17,4,4,5⟩⟩ :=
  splitC 1 3 1 1 1 leaf97 branch91 (by decide +kernel)
theorem branch93 : Cone.Positive ⟨⟨34,17,18,18⟩,⟨15,8,7,7⟩,⟨15,7,7,7⟩,⟨7,4,4,5⟩⟩ :=
  splitC 0 3 1 2 1 leaf96 branch92 (by decide +kernel)
theorem branch94 : Cone.Positive ⟨⟨34,17,18,18⟩,⟨15,8,7,7⟩,⟨15,7,7,7⟩,⟨7,4,3,5⟩⟩ :=
  splitC 2 3 1 1 2 leaf95 branch93 (by decide +kernel)
theorem branch95 : Cone.Positive ⟨⟨4,17,18,18⟩,⟨2,8,7,7⟩,⟨2,7,7,7⟩,⟨1,4,3,5⟩⟩ :=
  splitC 0 2 4 1 1 branch89 branch94 (by decide +kernel)
theorem branch96 : Cone.Positive ⟨⟨35,36,18,18⟩,⟨15,15,7,7⟩,⟨14,13,7,7⟩,⟨9,9,4,5⟩⟩ :=
  splitC 2 3 1 1 1 leaf104 leaf105 (by decide +kernel)
theorem branch97 : Cone.Positive ⟨⟨35,9,18,18⟩,⟨15,4,7,7⟩,⟨14,3,7,7⟩,⟨9,2,4,5⟩⟩ :=
  splitC 1 3 2 1 1 leaf103 branch96 (by decide +kernel)
theorem branch98 : Cone.Positive ⟨⟨17,9,18,18⟩,⟨8,4,7,7⟩,⟨7,3,7,7⟩,⟨4,2,4,5⟩⟩ :=
  splitC 0 3 1 1 1 leaf102 branch97 (by decide +kernel)
theorem branch99 : Cone.Positive ⟨⟨17,9,18,18⟩,⟨8,4,7,7⟩,⟨7,3,7,7⟩,⟨4,2,3,5⟩⟩ :=
  splitC 2 3 1 1 2 leaf101 branch98 (by decide +kernel)
theorem branch100 : Cone.Positive ⟨⟨4,9,18,18⟩,⟨2,4,7,7⟩,⟨2,3,7,7⟩,⟨1,2,3,5⟩⟩ :=
  splitC 0 1 2 1 1 branch95 branch99 (by decide +kernel)
theorem branch101 : Cone.Positive ⟨⟨18,36,146,18⟩,⟨7,15,57,7⟩,⟨7,13,53,7⟩,⟨4,9,35,5⟩⟩ :=
  splitC 0 3 1 1 1 leaf110 leaf111 (by decide +kernel)
theorem branch102 : Cone.Positive ⟨⟨18,36,74,18⟩,⟨7,15,29,7⟩,⟨7,13,25,7⟩,⟨4,9,15,5⟩⟩ :=
  splitC 2 3 1 4 1 leaf109 branch101 (by decide +kernel)
theorem branch103 : Cone.Positive ⟨⟨18,9,74,18⟩,⟨7,4,29,7⟩,⟨7,3,25,7⟩,⟨4,2,15,5⟩⟩ :=
  splitC 1 3 2 1 1 leaf108 branch102 (by decide +kernel)
theorem branch104 : Cone.Positive ⟨⟨36,146,74,18⟩,⟨14,57,27,7⟩,⟨14,53,27,7⟩,⟨9,35,17,5⟩⟩ :=
  splitC 2 3 1 4 1 leaf115 leaf116 (by decide +kernel)
theorem branch105 : Cone.Positive ⟨⟨18,146,74,18⟩,⟨7,57,27,7⟩,⟨7,53,27,7⟩,⟨4,35,17,5⟩⟩ :=
  splitC 0 3 1 1 1 leaf114 branch104 (by decide +kernel)
theorem branch106 : Cone.Positive ⟨⟨18,74,74,18⟩,⟨7,29,27,7⟩,⟨7,25,27,7⟩,⟨4,15,17,5⟩⟩ :=
  splitC 1 3 1 4 1 leaf113 branch105 (by decide +kernel)
theorem branch107 : Cone.Positive ⟨⟨18,74,38,18⟩,⟨7,29,13,7⟩,⟨7,25,13,7⟩,⟨4,15,7,5⟩⟩ :=
  splitC 2 3 1 2 1 leaf112 branch106 (by decide +kernel)
theorem branch108 : Cone.Positive ⟨⟨18,9,38,18⟩,⟨7,4,13,7⟩,⟨7,3,13,7⟩,⟨4,2,7,5⟩⟩ :=
  splitC 1 2 4 1 1 branch103 branch107 (by decide +kernel)
theorem branch109 : Cone.Positive ⟨⟨18,9,38,18⟩,⟨7,4,13,7⟩,⟨7,3,13,7⟩,⟨3,2,7,5⟩⟩ :=
  splitC 0 3 1 1 2 leaf107 branch108 (by decide +kernel)
theorem branch110 : Cone.Positive ⟨⟨18,9,10,18⟩,⟨7,4,3,7⟩,⟨7,3,3,7⟩,⟨3,2,1,5⟩⟩ :=
  splitC 2 3 2 1 1 leaf106 branch109 (by decide +kernel)
theorem branch111 : Cone.Positive ⟨⟨4,9,10,18⟩,⟨2,4,3,7⟩,⟨2,3,3,7⟩,⟨1,2,1,5⟩⟩ :=
  splitC 0 2 2 1 1 branch100 branch110 (by decide +kernel)
theorem branch112 : Cone.Positive ⟨⟨146,74,74,74⟩,⟨61,31,29,29⟩,⟨49,23,25,25⟩,⟨35,17,15,19⟩⟩ :=
  splitC 2 3 1 1 2 leaf120 leaf121 (by decide +kernel)
theorem branch113 : Cone.Positive ⟨⟨9,74,74,74⟩,⟨4,31,29,29⟩,⟨3,23,25,25⟩,⟨2,17,15,19⟩⟩ :=
  splitC 0 3 8 1 1 leaf119 branch112 (by decide +kernel)
theorem branch114 : Cone.Positive ⟨⟨74,150,74,74⟩,⟨31,59,29,29⟩,⟨23,47,25,25⟩,⟨17,33,15,19⟩⟩ :=
  splitC 2 3 1 1 2 leaf123 leaf124 (by decide +kernel)
theorem branch115 : Cone.Positive ⟨⟨74,38,74,74⟩,⟨31,15,29,29⟩,⟨23,11,25,25⟩,⟨17,9,15,19⟩⟩ :=
  splitC 1 2 2 1 1 leaf122 branch114 (by decide +kernel)
theorem branch116 : Cone.Positive ⟨⟨9,38,74,74⟩,⟨4,15,29,29⟩,⟨3,11,25,25⟩,⟨2,9,15,19⟩⟩ :=
  splitC 0 1 4 1 1 branch113 branch115 (by decide +kernel)
theorem branch117 : Cone.Positive ⟨⟨146,74,74,36⟩,⟨61,29,29,15⟩,⟨49,25,25,13⟩,⟨35,19,15,9⟩⟩ :=
  splitC 1 2 1 1 2 leaf126 leaf127 (by decide +kernel)
theorem branch118 : Cone.Positive ⟨⟨9,74,74,36⟩,⟨4,29,29,15⟩,⟨3,25,25,13⟩,⟨2,19,15,9⟩⟩ :=
  splitC 0 1 8 1 1 leaf125 branch117 (by decide +kernel)
theorem branch119 : Cone.Positive ⟨⟨36,74,74,146⟩,⟨15,29,29,57⟩,⟨13,25,25,53⟩,⟨9,19,15,35⟩⟩ :=
  splitC 1 2 1 1 2 leaf128 leaf129 (by decide +kernel)
theorem branch120 : Cone.Positive ⟨⟨36,74,74,18⟩,⟨15,29,29,7⟩,⟨13,25,25,7⟩,⟨9,19,15,5⟩⟩ :=
  splitC 2 3 1 4 1 branch119 leaf130 (by decide +kernel)
theorem branch121 : Cone.Positive ⟨⟨9,74,74,18⟩,⟨4,29,29,7⟩,⟨3,25,25,7⟩,⟨2,19,15,5⟩⟩ :=
  splitC 0 3 2 1 1 branch118 branch120 (by decide +kernel)
theorem branch122 : Cone.Positive ⟨⟨9,38,74,18⟩,⟨4,15,29,7⟩,⟨3,11,25,7⟩,⟨2,9,15,5⟩⟩ :=
  splitC 1 3 1 2 1 branch116 branch121 (by decide +kernel)
theorem branch123 : Cone.Positive ⟨⟨74,150,19,74⟩,⟨29,59,7,29⟩,⟨25,47,6,25⟩,⟨15,33,4,19⟩⟩ :=
  splitC 0 3 1 1 2 leaf131 leaf132 (by decide +kernel)
theorem branch124 : Cone.Positive ⟨⟨74,38,19,74⟩,⟨29,15,7,29⟩,⟨25,11,6,25⟩,⟨15,9,4,19⟩⟩ :=
  splitC 0 1 1 2 1 branch123 leaf133 (by decide +kernel)
theorem branch125 : Cone.Positive ⟨⟨74,19,150,74⟩,⟨29,7,55,29⟩,⟨25,6,51,25⟩,⟨15,4,33,19⟩⟩ :=
  splitC 0 3 1 1 2 leaf135 leaf136 (by decide +kernel)
theorem branch126 : Cone.Positive ⟨⟨74,19,38,74⟩,⟨29,7,13,29⟩,⟨25,6,13,25⟩,⟨15,4,7,19⟩⟩ :=
  splitC 2 3 2 1 1 leaf134 branch125 (by decide +kernel)
theorem branch127 : Cone.Positive ⟨⟨74,38,38,74⟩,⟨29,15,13,29⟩,⟨25,11,13,25⟩,⟨15,9,7,19⟩⟩ :=
  splitC 1 2 1 1 4 branch124 branch126 (by decide +kernel)
theorem branch128 : Cone.Positive ⟨⟨74,74,150,74⟩,⟨29,29,55,27⟩,⟨25,25,51,27⟩,⟨15,19,33,17⟩⟩ :=
  splitC 0 1 1 1 2 leaf137 leaf138 (by decide +kernel)
theorem branch129 : Cone.Positive ⟨⟨74,74,38,74⟩,⟨29,29,13,27⟩,⟨25,25,13,27⟩,⟨15,19,7,17⟩⟩ :=
  splitC 1 2 1 2 1 branch128 leaf139 (by decide +kernel)
theorem branch130 : Cone.Positive ⟨⟨74,74,74,146⟩,⟨29,29,27,57⟩,⟨25,25,27,53⟩,⟨15,19,17,35⟩⟩ :=
  splitC 0 1 1 1 2 leaf140 leaf141 (by decide +kernel)
theorem branch131 : Cone.Positive ⟨⟨146,146,74,18⟩,⟨57,57,27,7⟩,⟨53,53,27,7⟩,⟨35,39,17,5⟩⟩ :=
  splitC 2 3 1 4 1 leaf143 leaf144 (by decide +kernel)
theorem branch132 : Cone.Positive ⟨⟨146,74,74,18⟩,⟨57,29,27,7⟩,⟨53,25,27,7⟩,⟨35,19,17,5⟩⟩ :=
  splitC 1 3 1 4 1 leaf142 branch131 (by decide +kernel)
theorem branch133 : Cone.Positive ⟨⟨74,74,74,18⟩,⟨29,29,27,7⟩,⟨25,25,27,7⟩,⟨15,19,17,5⟩⟩ :=
  splitC 0 3 1 4 1 branch130 branch132 (by decide +kernel)
theorem branch134 : Cone.Positive ⟨⟨74,74,38,18⟩,⟨29,29,13,7⟩,⟨25,25,13,7⟩,⟨15,19,7,5⟩⟩ :=
  splitC 2 3 1 2 1 branch129 branch133 (by decide +kernel)
theorem branch135 : Cone.Positive ⟨⟨74,38,38,18⟩,⟨29,15,13,7⟩,⟨25,11,13,7⟩,⟨15,9,7,5⟩⟩ :=
  splitC 1 3 1 2 1 branch127 branch134 (by decide +kernel)
theorem branch136 : Cone.Positive ⟨⟨9,38,38,18⟩,⟨4,15,13,7⟩,⟨3,11,13,7⟩,⟨2,9,7,5⟩⟩ :=
  splitC 0 2 4 1 1 branch122 branch135 (by decide +kernel)
theorem branch137 : Cone.Positive ⟨⟨9,38,10,18⟩,⟨4,15,3,7⟩,⟨3,11,3,7⟩,⟨2,9,1,5⟩⟩ :=
  splitC 2 3 2 1 1 leaf118 branch136 (by decide +kernel)
theorem branch138 : Cone.Positive ⟨⟨9,5,10,18⟩,⟨4,2,3,7⟩,⟨3,1,3,7⟩,⟨2,1,1,5⟩⟩ :=
  splitC 1 3 4 1 1 leaf117 branch137 (by decide +kernel)
theorem branch139 : Cone.Positive ⟨⟨4,5,10,18⟩,⟨2,2,3,7⟩,⟨2,1,3,7⟩,⟨1,1,1,5⟩⟩ :=
  splitC 0 1 1 1 1 branch111 branch138 (by decide +kernel)
theorem branch140 : Cone.Positive ⟨⟨33,17,34,17⟩,⟨16,8,15,8⟩,⟨15,7,15,7⟩,⟨9,4,9,5⟩⟩ :=
  splitC 1 3 1 1 1 leaf146 leaf147 (by decide +kernel)
theorem branch141 : Cone.Positive ⟨⟨4,17,34,17⟩,⟨2,8,15,8⟩,⟨2,7,15,7⟩,⟨1,4,9,5⟩⟩ :=
  splitC 0 3 4 1 1 leaf145 branch140 (by decide +kernel)
theorem branch142 : Cone.Positive ⟨⟨34,17,35,17⟩,⟨15,8,15,8⟩,⟨15,7,14,7⟩,⟨9,4,9,5⟩⟩ :=
  splitC 1 3 1 1 1 leaf148 leaf149 (by decide +kernel)
theorem branch143 : Cone.Positive ⟨⟨34,17,18,17⟩,⟨15,8,7,8⟩,⟨15,7,7,7⟩,⟨9,4,5,5⟩⟩ :=
  splitC 1 2 1 1 1 branch142 leaf150 (by decide +kernel)
theorem branch144 : Cone.Positive ⟨⟨4,17,18,17⟩,⟨2,8,7,8⟩,⟨2,7,7,7⟩,⟨1,4,5,5⟩⟩ :=
  splitC 0 2 4 1 1 branch141 branch143 (by decide +kernel)
theorem branch145 : Cone.Positive ⟨⟨17,35,35,17⟩,⟨8,16,15,8⟩,⟨7,13,14,7⟩,⟨4,9,9,5⟩⟩ :=
  splitC 0 3 1 1 1 leaf152 leaf153 (by decide +kernel)
theorem branch146 : Cone.Positive ⟨⟨17,9,35,17⟩,⟨8,4,15,8⟩,⟨7,3,14,7⟩,⟨4,2,9,5⟩⟩ :=
  splitC 1 3 2 1 1 leaf151 branch145 (by decide +kernel)
theorem branch147 : Cone.Positive ⟨⟨35,9,36,17⟩,⟨15,4,15,8⟩,⟨14,3,13,7⟩,⟨9,2,9,5⟩⟩ :=
  splitC 1 3 2 1 1 leaf154 leaf155 (by decide +kernel)
theorem branch148 : Cone.Positive ⟨⟨35,9,18,17⟩,⟨15,4,7,8⟩,⟨14,3,7,7⟩,⟨9,2,5,5⟩⟩ :=
  splitC 1 2 2 1 1 branch147 leaf156 (by decide +kernel)
theorem branch149 : Cone.Positive ⟨⟨17,9,18,17⟩,⟨8,4,7,8⟩,⟨7,3,7,7⟩,⟨4,2,5,5⟩⟩ :=
  splitC 0 2 1 1 1 branch146 branch148 (by decide +kernel)
#print axioms branch0
end MAIS.O4.Dense.Pack

