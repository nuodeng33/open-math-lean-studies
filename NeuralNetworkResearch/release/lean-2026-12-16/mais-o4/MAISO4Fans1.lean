import MAISO4Fans0
namespace MAIS.O4.Dense.Pack
set_option Elab.async false
theorem branch150 : Cone.Positive ⟨⟨4,9,18,17⟩,⟨2,4,7,8⟩,⟨2,3,7,7⟩,⟨1,2,5,5⟩⟩ :=
  splitC 0 1 2 1 1 branch144 branch149 (by decide +kernel)
theorem branch151 : Cone.Positive ⟨⟨35,9,36,18⟩,⟨16,4,15,8⟩,⟨13,3,13,6⟩,⟨9,2,9,5⟩⟩ :=
  splitC 1 3 2 1 1 leaf158 leaf159 (by decide +kernel)
theorem branch152 : Cone.Positive ⟨⟨35,9,18,18⟩,⟨16,4,7,8⟩,⟨13,3,7,6⟩,⟨9,2,5,5⟩⟩ :=
  splitC 1 2 2 1 1 branch151 leaf160 (by decide +kernel)
theorem branch153 : Cone.Positive ⟨⟨17,9,18,18⟩,⟨8,4,7,8⟩,⟨7,3,7,6⟩,⟨5,2,5,5⟩⟩ :=
  splitC 0 1 1 2 1 leaf157 branch152 (by decide +kernel)
theorem branch154 : Cone.Positive ⟨⟨17,9,18,9⟩,⟨8,4,7,4⟩,⟨7,3,7,3⟩,⟨5,2,5,3⟩⟩ :=
  splitC 1 3 1 1 1 branch153 leaf161 (by decide +kernel)
theorem branch155 : Cone.Positive ⟨⟨4,9,18,9⟩,⟨2,4,7,4⟩,⟨2,3,7,3⟩,⟨1,2,5,3⟩⟩ :=
  splitC 0 3 2 1 1 branch150 branch154 (by decide +kernel)
theorem branch156 : Cone.Positive ⟨⟨9,19,38,19⟩,⟨4,8,15,8⟩,⟨3,5,11,5⟩,⟨2,4,9,5⟩⟩ :=
  splitC 0 3 2 1 1 leaf162 leaf163 (by decide +kernel)
theorem branch157 : Cone.Positive ⟨⟨9,5,38,19⟩,⟨4,2,15,8⟩,⟨3,1,11,5⟩,⟨2,1,9,5⟩⟩ :=
  splitC 0 1 1 2 1 branch156 leaf164 (by decide +kernel)
theorem branch158 : Cone.Positive ⟨⟨9,37,74,18⟩,⟨4,16,31,8⟩,⟨3,11,23,6⟩,⟨2,9,17,5⟩⟩ :=
  splitC 0 3 2 1 1 leaf165 leaf166 (by decide +kernel)
theorem branch159 : Cone.Positive ⟨⟨9,37,38,18⟩,⟨4,16,15,8⟩,⟨3,11,11,6⟩,⟨2,9,9,5⟩⟩ :=
  splitC 0 2 4 1 1 branch158 leaf167 (by decide +kernel)
theorem branch160 : Cone.Positive ⟨⟨9,19,38,18⟩,⟨4,8,15,8⟩,⟨3,5,11,6⟩,⟨2,5,9,5⟩⟩ :=
  splitC 0 1 2 1 1 branch159 leaf168 (by decide +kernel)
theorem branch161 : Cone.Positive ⟨⟨9,19,38,9⟩,⟨4,8,15,4⟩,⟨3,5,11,3⟩,⟨2,5,9,3⟩⟩ :=
  splitC 0 3 1 1 1 branch160 leaf169 (by decide +kernel)
theorem branch162 : Cone.Positive ⟨⟨9,5,38,9⟩,⟨4,2,15,4⟩,⟨3,1,11,3⟩,⟨2,1,9,3⟩⟩ :=
  splitC 1 3 2 1 1 branch157 branch161 (by decide +kernel)
theorem branch163 : Cone.Positive ⟨⟨9,74,146,18⟩,⟨4,31,61,8⟩,⟨3,23,49,6⟩,⟨2,17,35,5⟩⟩ :=
  splitC 0 3 2 1 1 leaf170 leaf171 (by decide +kernel)
theorem branch164 : Cone.Positive ⟨⟨9,74,74,18⟩,⟨4,31,29,8⟩,⟨3,23,25,6⟩,⟨2,17,19,5⟩⟩ :=
  splitC 0 2 8 1 1 branch163 leaf172 (by decide +kernel)
theorem branch165 : Cone.Positive ⟨⟨9,38,74,18⟩,⟨4,15,29,8⟩,⟨3,11,25,6⟩,⟨2,9,19,5⟩⟩ :=
  splitC 0 1 4 1 1 branch164 leaf173 (by decide +kernel)
theorem branch166 : Cone.Positive ⟨⟨9,146,36,18⟩,⟨4,61,15,8⟩,⟨3,49,13,6⟩,⟨2,35,9,5⟩⟩ :=
  splitC 0 3 2 1 1 leaf174 leaf175 (by decide +kernel)
theorem branch167 : Cone.Positive ⟨⟨9,74,36,18⟩,⟨4,29,15,8⟩,⟨3,25,13,6⟩,⟨2,19,9,5⟩⟩ :=
  splitC 0 1 8 1 1 branch166 leaf176 (by decide +kernel)
theorem branch168 : Cone.Positive ⟨⟨9,74,18,18⟩,⟨4,29,7,8⟩,⟨3,25,7,6⟩,⟨2,19,5,5⟩⟩ :=
  splitC 0 2 2 1 1 branch167 leaf177 (by decide +kernel)
theorem branch169 : Cone.Positive ⟨⟨9,38,18,18⟩,⟨4,15,7,8⟩,⟨3,11,7,6⟩,⟨2,9,5,5⟩⟩ :=
  splitC 1 2 1 2 1 branch165 branch168 (by decide +kernel)
theorem branch170 : Cone.Positive ⟨⟨9,38,18,9⟩,⟨4,15,7,4⟩,⟨3,11,7,3⟩,⟨2,9,5,3⟩⟩ :=
  splitC 0 3 1 1 1 branch169 leaf178 (by decide +kernel)
theorem branch171 : Cone.Positive ⟨⟨9,5,18,9⟩,⟨4,2,7,4⟩,⟨3,1,7,3⟩,⟨2,1,5,3⟩⟩ :=
  splitC 1 2 4 1 1 branch162 branch170 (by decide +kernel)
theorem branch172 : Cone.Positive ⟨⟨4,5,18,9⟩,⟨2,2,7,4⟩,⟨2,1,7,3⟩,⟨1,1,5,3⟩⟩ :=
  splitC 0 1 1 1 1 branch155 branch171 (by decide +kernel)
theorem branch173 : Cone.Positive ⟨⟨4,9,18,2⟩,⟨2,4,7,1⟩,⟨2,3,7,1⟩,⟨1,3,5,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf179 leaf180 (by decide +kernel)
theorem branch174 : Cone.Positive ⟨⟨4,5,18,2⟩,⟨2,2,7,1⟩,⟨2,1,7,1⟩,⟨1,1,5,1⟩⟩ :=
  splitC 1 3 1 2 1 branch172 branch173 (by decide +kernel)
theorem branch175 : Cone.Positive ⟨⟨4,5,10,2⟩,⟨2,2,3,1⟩,⟨2,1,3,1⟩,⟨1,1,1,1⟩⟩ :=
  splitC 2 3 1 4 1 branch139 branch174 (by decide +kernel)
theorem branch176 : Cone.Positive ⟨⟨2,5,10,2⟩,⟨1,2,3,1⟩,⟨1,1,3,1⟩,⟨0,1,1,1⟩⟩ :=
  splitC 0 3 1 1 1 leaf83 branch175 (by decide +kernel)
theorem branch177 : Cone.Positive ⟨⟨10,5,11,10⟩,⟨3,2,3,3⟩,⟨3,1,2,3⟩,⟨1,1,2,3⟩⟩ :=
  splitC 0 3 1 1 2 leaf181 leaf182 (by decide +kernel)
theorem branch178 : Cone.Positive ⟨⟨10,11,22,10⟩,⟨3,3,5,3⟩,⟨3,2,5,3⟩,⟨2,2,3,3⟩⟩ :=
  splitC 2 3 1 2 1 leaf184 leaf185 (by decide +kernel)
theorem branch179 : Cone.Positive ⟨⟨10,11,22,10⟩,⟨3,3,5,3⟩,⟨3,2,5,3⟩,⟨1,2,3,3⟩⟩ :=
  splitC 0 3 1 1 2 leaf183 branch178 (by decide +kernel)
theorem branch180 : Cone.Positive ⟨⟨22,11,22,10⟩,⟨5,3,5,3⟩,⟨5,2,5,3⟩,⟨3,2,5,3⟩⟩ :=
  splitC 0 3 1 2 1 leaf187 leaf188 (by decide +kernel)
theorem branch181 : Cone.Positive ⟨⟨22,11,6,10⟩,⟨5,3,1,3⟩,⟨5,2,1,3⟩,⟨3,2,1,3⟩⟩ :=
  splitC 2 3 2 1 1 leaf186 branch180 (by decide +kernel)
theorem branch182 : Cone.Positive ⟨⟨10,11,6,10⟩,⟨3,3,1,3⟩,⟨3,2,1,3⟩,⟨1,2,1,3⟩⟩ :=
  splitC 0 2 1 2 1 branch179 branch181 (by decide +kernel)
theorem branch183 : Cone.Positive ⟨⟨10,5,6,10⟩,⟨3,2,1,3⟩,⟨3,1,1,3⟩,⟨1,1,1,3⟩⟩ :=
  splitC 1 2 1 1 1 branch177 branch182 (by decide +kernel)
theorem branch184 : Cone.Positive ⟨⟨74,74,74,18⟩,⟨27,29,27,7⟩,⟨27,25,27,7⟩,⟨17,19,19,5⟩⟩ :=
  splitC 0 3 1 4 1 leaf195 leaf196 (by decide +kernel)
theorem branch185 : Cone.Positive ⟨⟨74,74,38,18⟩,⟨27,29,13,7⟩,⟨27,25,13,7⟩,⟨17,19,9,5⟩⟩ :=
  splitC 2 3 1 2 1 leaf194 branch184 (by decide +kernel)
theorem branch186 : Cone.Positive ⟨⟨74,38,38,18⟩,⟨27,15,13,7⟩,⟨27,11,13,7⟩,⟨17,9,9,5⟩⟩ :=
  splitC 1 3 1 2 1 leaf193 branch185 (by decide +kernel)
theorem branch187 : Cone.Positive ⟨⟨38,38,38,18⟩,⟨13,15,13,7⟩,⟨13,11,13,7⟩,⟨7,9,9,5⟩⟩ :=
  splitC 0 3 1 2 1 leaf192 branch186 (by decide +kernel)
theorem branch188 : Cone.Positive ⟨⟨38,38,10,18⟩,⟨13,15,3,7⟩,⟨13,11,3,7⟩,⟨7,9,2,5⟩⟩ :=
  splitC 2 3 2 1 1 leaf191 branch187 (by decide +kernel)
theorem branch189 : Cone.Positive ⟨⟨38,5,10,18⟩,⟨13,2,3,7⟩,⟨13,1,3,7⟩,⟨7,1,2,5⟩⟩ :=
  splitC 1 3 4 1 1 leaf190 branch188 (by decide +kernel)
theorem branch190 : Cone.Positive ⟨⟨10,5,10,18⟩,⟨3,2,3,7⟩,⟨3,1,3,7⟩,⟨1,1,2,5⟩⟩ :=
  splitC 0 3 2 1 1 leaf189 branch189 (by decide +kernel)
theorem branch191 : Cone.Positive ⟨⟨10,5,10,18⟩,⟨3,2,3,7⟩,⟨3,1,3,7⟩,⟨1,1,3,5⟩⟩ :=
  splitC 0 2 1 1 2 branch190 leaf197 (by decide +kernel)
theorem branch192 : Cone.Positive ⟨⟨18,5,10,2⟩,⟨7,2,3,1⟩,⟨7,1,3,1⟩,⟨5,1,3,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf198 leaf199 (by decide +kernel)
theorem branch193 : Cone.Positive ⟨⟨10,5,10,2⟩,⟨3,2,3,1⟩,⟨3,1,3,1⟩,⟨1,1,3,1⟩⟩ :=
  splitC 0 3 1 4 1 branch191 branch192 (by decide +kernel)
theorem branch194 : Cone.Positive ⟨⟨10,5,6,2⟩,⟨3,2,1,1⟩,⟨3,1,1,1⟩,⟨1,1,1,1⟩⟩ :=
  splitC 2 3 1 2 1 branch183 branch193 (by decide +kernel)
theorem branch195 : Cone.Positive ⟨⟨2,5,6,2⟩,⟨1,2,1,1⟩,⟨1,1,1,1⟩,⟨0,1,1,1⟩⟩ :=
  splitC 0 2 2 1 1 branch176 branch194 (by decide +kernel)
theorem branch196 : Cone.Positive ⟨⟨2,3,6,2⟩,⟨1,1,1,1⟩,⟨1,0,1,1⟩,⟨0,0,1,1⟩⟩ :=
  splitC 1 3 1 1 1 leaf82 branch195 (by decide +kernel)
theorem branch197 : Cone.Positive ⟨⟨2,3,1,2⟩,⟨1,1,0,1⟩,⟨1,0,0,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 2 3 4 1 1 leaf81 branch196 (by decide +kernel)
theorem branch198 : Cone.Positive ⟨⟨2,1,1,2⟩,⟨1,1,0,1⟩,⟨1,0,0,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 1 2 1 2 1 branch79 branch197 (by decide +kernel)
theorem branch199 : Cone.Positive ⟨⟨9,18,5,5⟩,⟨4,9,2,2⟩,⟨3,5,1,1⟩,⟨3,5,1,2⟩⟩ :=
  splitC 2 3 1 1 1 leaf204 leaf205 (by decide +kernel)
theorem branch200 : Cone.Positive ⟨⟨9,8,5,5⟩,⟨4,5,2,2⟩,⟨3,3,1,1⟩,⟨3,3,1,2⟩⟩ :=
  splitC 1 2 1 2 1 leaf203 branch199 (by decide +kernel)
theorem branch201 : Cone.Positive ⟨⟨2,8,5,5⟩,⟨1,5,2,2⟩,⟨1,3,1,1⟩,⟨1,3,1,2⟩⟩ :=
  splitC 0 2 2 1 1 leaf202 branch200 (by decide +kernel)
theorem branch202 : Cone.Positive ⟨⟨18,9,5,5⟩,⟨9,5,2,2⟩,⟨5,2,1,1⟩,⟨5,3,1,2⟩⟩ :=
  splitC 2 3 1 1 1 leaf208 leaf209 (by decide +kernel)
theorem branch203 : Cone.Positive ⟨⟨8,9,5,5⟩,⟨5,5,2,2⟩,⟨3,2,1,1⟩,⟨3,3,1,2⟩⟩ :=
  splitC 0 2 1 2 1 leaf207 branch202 (by decide +kernel)
theorem branch204 : Cone.Positive ⟨⟨8,4,5,5⟩,⟨5,3,2,2⟩,⟨3,1,1,1⟩,⟨3,1,1,2⟩⟩ :=
  splitC 1 3 1 1 1 leaf206 branch203 (by decide +kernel)
theorem branch205 : Cone.Positive ⟨⟨2,4,5,5⟩,⟨1,3,2,2⟩,⟨1,1,1,1⟩,⟨1,1,1,2⟩⟩ :=
  splitC 0 1 2 1 1 branch201 branch204 (by decide +kernel)
theorem branch206 : Cone.Positive ⟨⟨5,9,5,10⟩,⟨2,5,2,5⟩,⟨1,2,1,1⟩,⟨2,3,1,3⟩⟩ :=
  splitC 0 2 1 1 1 leaf210 leaf211 (by decide +kernel)
theorem branch207 : Cone.Positive ⟨⟨9,4,5,10⟩,⟨5,3,2,5⟩,⟨2,1,1,1⟩,⟨3,1,1,3⟩⟩ :=
  splitC 1 2 1 1 1 leaf212 leaf213 (by decide +kernel)
theorem branch208 : Cone.Positive ⟨⟨5,4,5,10⟩,⟨2,3,2,5⟩,⟨1,1,1,1⟩,⟨2,1,1,3⟩⟩ :=
  splitC 0 1 1 1 1 branch206 branch207 (by decide +kernel)
theorem branch209 : Cone.Positive ⟨⟨5,10,5,11⟩,⟨2,5,2,4⟩,⟨1,1,1,1⟩,⟨2,3,1,3⟩⟩ :=
  splitC 0 2 1 1 1 leaf214 leaf215 (by decide +kernel)
theorem branch210 : Cone.Positive ⟨⟨5,10,5,3⟩,⟨2,5,2,1⟩,⟨1,1,1,0⟩,⟨2,3,1,1⟩⟩ :=
  splitC 2 3 1 2 1 branch209 leaf216 (by decide +kernel)
theorem branch211 : Cone.Positive ⟨⟨5,4,5,3⟩,⟨2,3,2,1⟩,⟨1,1,1,0⟩,⟨2,1,1,1⟩⟩ :=
  splitC 1 3 1 2 1 branch208 branch210 (by decide +kernel)
theorem branch212 : Cone.Positive ⟨⟨2,4,5,3⟩,⟨1,3,2,1⟩,⟨1,1,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 1 1 branch205 branch211 (by decide +kernel)
theorem branch213 : Cone.Positive ⟨⟨5,9,10,10⟩,⟨2,5,5,5⟩,⟨1,2,1,1⟩,⟨1,2,1,3⟩⟩ :=
  splitC 2 3 1 1 2 leaf217 leaf218 (by decide +kernel)
theorem branch214 : Cone.Positive ⟨⟨9,18,10,10⟩,⟨5,11,5,5⟩,⟨2,3,1,1⟩,⟨2,3,1,3⟩⟩ :=
  splitC 2 3 1 1 2 leaf220 leaf221 (by decide +kernel)
theorem branch215 : Cone.Positive ⟨⟨9,4,10,10⟩,⟨5,3,5,5⟩,⟨2,1,1,1⟩,⟨2,1,1,3⟩⟩ :=
  splitC 1 2 2 1 1 leaf219 branch214 (by decide +kernel)
theorem branch216 : Cone.Positive ⟨⟨5,4,10,10⟩,⟨2,3,5,5⟩,⟨1,1,1,1⟩,⟨1,1,1,3⟩⟩ :=
  splitC 0 1 1 1 1 branch213 branch215 (by decide +kernel)
theorem branch217 : Cone.Positive ⟨⟨82,20,20,42⟩,⟨33,9,9,17⟩,⟨13,3,3,5⟩,⟨17,4,3,9⟩⟩ :=
  splitC 2 3 2 1 1 leaf224 leaf225 (by decide +kernel)
theorem branch218 : Cone.Positive ⟨⟨5,20,20,42⟩,⟨2,9,9,17⟩,⟨1,3,3,5⟩,⟨1,4,3,9⟩⟩ :=
  splitC 0 3 8 1 1 leaf223 branch217 (by decide +kernel)
theorem branch219 : Cone.Positive ⟨⟨20,82,20,42⟩,⟨9,37,9,17⟩,⟨3,9,3,5⟩,⟨4,17,3,9⟩⟩ :=
  splitC 2 3 2 1 1 leaf227 leaf228 (by decide +kernel)
theorem branch220 : Cone.Positive ⟨⟨20,10,20,42⟩,⟨9,5,9,17⟩,⟨3,1,3,5⟩,⟨4,2,3,9⟩⟩ :=
  splitC 1 3 4 1 1 leaf226 branch219 (by decide +kernel)
theorem branch221 : Cone.Positive ⟨⟨5,10,20,42⟩,⟨2,5,9,17⟩,⟨1,1,3,5⟩,⟨1,2,3,9⟩⟩ :=
  splitC 0 1 2 1 1 branch218 branch220 (by decide +kernel)
theorem branch222 : Cone.Positive ⟨⟨20,10,82,42⟩,⟨9,5,37,17⟩,⟨3,1,9,5⟩,⟨3,2,13,9⟩⟩ :=
  splitC 0 3 2 1 1 leaf230 leaf231 (by decide +kernel)
theorem branch223 : Cone.Positive ⟨⟨20,10,10,42⟩,⟨9,5,5,17⟩,⟨3,1,1,5⟩,⟨3,2,1,9⟩⟩ :=
  splitC 2 3 4 1 1 leaf229 branch222 (by decide +kernel)
theorem branch224 : Cone.Positive ⟨⟨5,10,10,42⟩,⟨2,5,5,17⟩,⟨1,1,1,5⟩,⟨1,2,1,9⟩⟩ :=
  splitC 0 2 2 1 1 branch221 branch223 (by decide +kernel)
theorem branch225 : Cone.Positive ⟨⟨42,10,10,42⟩,⟨17,5,5,19⟩,⟨5,1,1,3⟩,⟨9,2,1,7⟩⟩ :=
  splitC 0 2 1 4 1 leaf232 leaf233 (by decide +kernel)
theorem branch226 : Cone.Positive ⟨⟨42,10,10,22⟩,⟨17,5,5,9⟩,⟨5,1,1,1⟩,⟨9,2,1,5⟩⟩ :=
  splitC 2 3 2 1 1 branch225 leaf234 (by decide +kernel)
theorem branch227 : Cone.Positive ⟨⟨5,10,10,22⟩,⟨2,5,5,9⟩,⟨1,1,1,1⟩,⟨1,2,1,5⟩⟩ :=
  splitC 0 3 4 1 1 branch224 branch226 (by decide +kernel)
theorem branch228 : Cone.Positive ⟨⟨5,10,10,22⟩,⟨2,5,5,9⟩,⟨1,1,1,1⟩,⟨1,3,1,5⟩⟩ :=
  splitC 1 2 1 1 2 leaf222 branch227 (by decide +kernel)
theorem branch229 : Cone.Positive ⟨⟨5,10,22,3⟩,⟨2,5,9,1⟩,⟨1,1,1,0⟩,⟨1,3,5,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf235 leaf236 (by decide +kernel)
theorem branch230 : Cone.Positive ⟨⟨5,10,10,3⟩,⟨2,5,5,1⟩,⟨1,1,1,0⟩,⟨1,3,1,1⟩⟩ :=
  splitC 2 3 1 4 1 branch228 branch229 (by decide +kernel)
theorem branch231 : Cone.Positive ⟨⟨5,4,10,3⟩,⟨2,3,5,1⟩,⟨1,1,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 1 3 1 2 1 branch216 branch230 (by decide +kernel)
theorem branch232 : Cone.Positive ⟨⟨11,22,11,6⟩,⟨4,9,4,2⟩,⟨1,1,1,0⟩,⟨2,3,1,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf239 leaf240 (by decide +kernel)
theorem branch233 : Cone.Positive ⟨⟨11,10,11,6⟩,⟨4,5,4,2⟩,⟨1,1,1,0⟩,⟨2,1,1,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf238 branch232 (by decide +kernel)
theorem branch234 : Cone.Positive ⟨⟨5,10,11,6⟩,⟨2,5,4,2⟩,⟨1,1,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 1 1 leaf237 branch233 (by decide +kernel)
theorem branch235 : Cone.Positive ⟨⟨23,46,46,6⟩,⟨8,17,17,2⟩,⟨1,1,1,0⟩,⟨3,7,5,1⟩⟩ :=
  splitC 2 3 1 8 1 leaf245 leaf246 (by decide +kernel)
theorem branch236 : Cone.Positive ⟨⟨23,22,46,6⟩,⟨8,9,17,2⟩,⟨1,1,1,0⟩,⟨3,3,5,1⟩⟩ :=
  splitC 1 3 1 4 1 leaf244 branch235 (by decide +kernel)
theorem branch237 : Cone.Positive ⟨⟨11,22,46,6⟩,⟨4,9,17,2⟩,⟨1,1,1,0⟩,⟨1,3,5,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf243 branch236 (by decide +kernel)
theorem branch238 : Cone.Positive ⟨⟨11,22,22,6⟩,⟨4,9,9,2⟩,⟨1,1,1,0⟩,⟨1,3,1,1⟩⟩ :=
  splitC 2 3 1 4 1 leaf242 branch237 (by decide +kernel)
theorem branch239 : Cone.Positive ⟨⟨11,10,22,6⟩,⟨4,5,9,2⟩,⟨1,1,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf241 branch238 (by decide +kernel)
theorem branch240 : Cone.Positive ⟨⟨23,46,24,6⟩,⟨8,17,8,2⟩,⟨1,1,0,0⟩,⟨3,5,3,1⟩⟩ :=
  splitC 1 3 1 8 1 leaf251 leaf252 (by decide +kernel)
theorem branch241 : Cone.Positive ⟨⟨23,46,12,6⟩,⟨8,17,4,2⟩,⟨1,1,0,0⟩,⟨3,5,1,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf250 branch240 (by decide +kernel)
theorem branch242 : Cone.Positive ⟨⟨11,46,12,6⟩,⟨4,17,4,2⟩,⟨1,1,0,0⟩,⟨1,5,1,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf249 branch241 (by decide +kernel)
theorem branch243 : Cone.Positive ⟨⟨11,22,12,6⟩,⟨4,9,4,2⟩,⟨1,1,0,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 1 3 1 4 1 leaf248 branch242 (by decide +kernel)
theorem branch244 : Cone.Positive ⟨⟨11,22,3,6⟩,⟨4,9,1,2⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 2 3 2 1 1 leaf247 branch243 (by decide +kernel)
theorem branch245 : Cone.Positive ⟨⟨11,10,3,6⟩,⟨4,5,1,2⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 1 2 1 4 1 branch239 branch244 (by decide +kernel)
theorem branch246 : Cone.Positive ⟨⟨5,10,3,6⟩,⟨2,5,1,2⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 0 2 1 2 1 branch234 branch245 (by decide +kernel)
theorem branch247 : Cone.Positive ⟨⟨82,20,21,42⟩,⟨33,9,8,17⟩,⟨13,3,3,5⟩,⟨17,3,4,9⟩⟩ :=
  splitC 1 3 2 1 1 leaf254 leaf255 (by decide +kernel)
theorem branch248 : Cone.Positive ⟨⟨5,20,21,42⟩,⟨2,9,8,17⟩,⟨1,3,3,5⟩,⟨1,3,4,9⟩⟩ :=
  splitC 0 3 8 1 1 leaf253 branch247 (by decide +kernel)
theorem branch249 : Cone.Positive ⟨⟨21,20,42,42⟩,⟨8,9,17,17⟩,⟨3,3,5,5⟩,⟨4,3,7,9⟩⟩ :=
  splitC 1 3 2 1 1 leaf256 leaf257 (by decide +kernel)
theorem branch250 : Cone.Positive ⟨⟨21,20,11,42⟩,⟨8,9,4,17⟩,⟨3,3,1,5⟩,⟨4,3,2,9⟩⟩ :=
  splitC 1 2 1 2 1 branch249 leaf258 (by decide +kernel)
theorem branch251 : Cone.Positive ⟨⟨5,20,11,42⟩,⟨2,9,4,17⟩,⟨1,3,1,5⟩,⟨1,3,2,9⟩⟩ :=
  splitC 0 2 2 1 1 branch248 branch250 (by decide +kernel)
theorem branch252 : Cone.Positive ⟨⟨20,82,21,42⟩,⟨9,37,9,17⟩,⟨3,9,2,5⟩,⟨3,13,3,9⟩⟩ :=
  splitC 0 3 2 1 1 leaf260 leaf261 (by decide +kernel)
theorem branch253 : Cone.Positive ⟨⟨20,10,21,42⟩,⟨9,5,9,17⟩,⟨3,1,2,5⟩,⟨3,1,3,9⟩⟩ :=
  splitC 1 3 4 1 1 leaf259 branch252 (by decide +kernel)
theorem branch254 : Cone.Positive ⟨⟨20,21,42,42⟩,⟨9,9,17,17⟩,⟨3,2,5,5⟩,⟨3,3,7,9⟩⟩ :=
  splitC 0 3 2 1 1 leaf262 leaf263 (by decide +kernel)
theorem branch255 : Cone.Positive ⟨⟨20,21,11,42⟩,⟨9,9,4,17⟩,⟨3,2,1,5⟩,⟨3,3,2,9⟩⟩ :=
  splitC 0 2 1 2 1 branch254 leaf264 (by decide +kernel)
theorem branch256 : Cone.Positive ⟨⟨20,10,11,42⟩,⟨9,5,4,17⟩,⟨3,1,1,5⟩,⟨3,1,2,9⟩⟩ :=
  splitC 1 2 1 1 1 branch253 branch255 (by decide +kernel)
theorem branch257 : Cone.Positive ⟨⟨5,10,11,42⟩,⟨2,5,4,17⟩,⟨1,1,1,5⟩,⟨1,1,2,9⟩⟩ :=
  splitC 0 1 2 1 1 branch251 branch256 (by decide +kernel)
theorem branch258 : Cone.Positive ⟨⟨42,10,21,42⟩,⟨17,5,9,19⟩,⟨5,1,2,3⟩,⟨9,1,3,7⟩⟩ :=
  splitC 0 1 1 4 1 leaf265 leaf266 (by decide +kernel)
theorem branch259 : Cone.Positive ⟨⟨42,10,11,42⟩,⟨17,5,4,19⟩,⟨5,1,1,3⟩,⟨9,1,2,7⟩⟩ :=
  splitC 1 2 1 1 1 branch258 leaf267 (by decide +kernel)
theorem branch260 : Cone.Positive ⟨⟨42,10,11,22⟩,⟨17,5,4,9⟩,⟨5,1,1,1⟩,⟨9,1,2,5⟩⟩ :=
  splitC 1 3 2 1 1 branch259 leaf268 (by decide +kernel)
theorem branch261 : Cone.Positive ⟨⟨5,10,11,22⟩,⟨2,5,4,9⟩,⟨1,1,1,1⟩,⟨1,1,2,5⟩⟩ :=
  splitC 0 3 4 1 1 branch257 branch260 (by decide +kernel)
theorem branch262 : Cone.Positive ⟨⟨11,42,22,22⟩,⟨4,19,9,9⟩,⟨1,3,1,1⟩,⟨2,7,3,5⟩⟩ :=
  splitC 2 3 1 1 2 leaf270 leaf271 (by decide +kernel)
theorem branch263 : Cone.Positive ⟨⟨11,10,22,22⟩,⟨4,5,9,9⟩,⟨1,1,1,1⟩,⟨2,1,3,5⟩⟩ :=
  splitC 1 3 2 1 1 leaf269 branch262 (by decide +kernel)
theorem branch264 : Cone.Positive ⟨⟨11,22,23,22⟩,⟨4,9,8,9⟩,⟨1,1,1,1⟩,⟨2,3,4,5⟩⟩ :=
  splitC 1 3 1 1 2 leaf272 leaf273 (by decide +kernel)
theorem branch265 : Cone.Positive ⟨⟨23,22,46,22⟩,⟨8,9,17,9⟩,⟨1,1,1,1⟩,⟨4,3,7,5⟩⟩ :=
  splitC 1 3 1 1 2 leaf274 leaf275 (by decide +kernel)
theorem branch266 : Cone.Positive ⟨⟨23,22,6,22⟩,⟨8,9,2,9⟩,⟨1,1,0,1⟩,⟨4,3,1,5⟩⟩ :=
  splitC 1 2 1 4 1 branch265 leaf276 (by decide +kernel)
theorem branch267 : Cone.Positive ⟨⟨11,22,6,22⟩,⟨4,9,2,9⟩,⟨1,1,0,1⟩,⟨2,3,1,5⟩⟩ :=
  splitC 0 2 1 2 1 branch264 branch266 (by decide +kernel)
theorem branch268 : Cone.Positive ⟨⟨11,10,6,22⟩,⟨4,5,2,9⟩,⟨1,1,0,1⟩,⟨2,1,1,5⟩⟩ :=
  splitC 1 2 1 2 1 branch263 branch267 (by decide +kernel)
theorem branch269 : Cone.Positive ⟨⟨5,10,6,22⟩,⟨2,5,2,9⟩,⟨1,1,0,1⟩,⟨1,1,1,5⟩⟩ :=
  splitC 0 2 1 1 1 branch261 branch268 (by decide +kernel)
theorem branch270 : Cone.Positive ⟨⟨5,22,6,3⟩,⟨2,9,2,1⟩,⟨1,1,0,0⟩,⟨1,5,1,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf277 leaf278 (by decide +kernel)
theorem branch271 : Cone.Positive ⟨⟨5,10,6,3⟩,⟨2,5,2,1⟩,⟨1,1,0,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 1 3 1 4 1 branch269 branch270 (by decide +kernel)
theorem branch272 : Cone.Positive ⟨⟨5,10,3,3⟩,⟨2,5,1,1⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 2 3 1 1 1 branch246 branch271 (by decide +kernel)
theorem branch273 : Cone.Positive ⟨⟨5,4,3,3⟩,⟨2,3,1,1⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 1 2 1 2 1 branch231 branch272 (by decide +kernel)
theorem branch274 : Cone.Positive ⟨⟨2,4,3,3⟩,⟨1,3,1,1⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 0 2 1 1 1 branch212 branch273 (by decide +kernel)
theorem branch275 : Cone.Positive ⟨⟨9,18,5,5⟩,⟨6,13,3,3⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 2 3 1 1 1 leaf281 leaf282 (by decide +kernel)
theorem branch276 : Cone.Positive ⟨⟨9,8,5,5⟩,⟨6,7,3,3⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 1 2 1 2 1 leaf280 branch275 (by decide +kernel)
theorem branch277 : Cone.Positive ⟨⟨4,8,5,5⟩,⟨3,7,3,3⟩,⟨1,1,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 0 2 1 1 1 leaf279 branch276 (by decide +kernel)
theorem branch278 : Cone.Positive ⟨⟨18,9,5,5⟩,⟨13,7,3,3⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 2 3 1 1 1 leaf285 leaf286 (by decide +kernel)
theorem branch279 : Cone.Positive ⟨⟨8,9,5,5⟩,⟨7,7,3,3⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 0 2 1 2 1 leaf284 branch278 (by decide +kernel)
theorem branch280 : Cone.Positive ⟨⟨8,1,5,5⟩,⟨7,1,3,3⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 1 3 4 1 1 leaf283 branch279 (by decide +kernel)
theorem branch281 : Cone.Positive ⟨⟨4,1,5,5⟩,⟨3,1,3,3⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 0 1 1 4 1 branch277 branch280 (by decide +kernel)
theorem branch282 : Cone.Positive ⟨⟨19,19,10,5⟩,⟨11,12,5,3⟩,⟨2,1,1,0⟩,⟨3,3,1,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf290 leaf291 (by decide +kernel)
theorem branch283 : Cone.Positive ⟨⟨19,9,10,5⟩,⟨11,6,5,3⟩,⟨2,1,1,0⟩,⟨3,1,1,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf289 branch282 (by decide +kernel)
theorem branch284 : Cone.Positive ⟨⟨9,9,10,5⟩,⟨6,6,5,3⟩,⟨1,1,1,0⟩,⟨2,1,1,1⟩⟩ :=
  splitC 0 2 1 1 1 leaf288 branch283 (by decide +kernel)
theorem branch285 : Cone.Positive ⟨⟨4,9,10,5⟩,⟨3,6,5,3⟩,⟨1,1,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 1 1 leaf287 branch284 (by decide +kernel)
theorem branch286 : Cone.Positive ⟨⟨19,10,10,5⟩,⟨12,6,5,3⟩,⟨1,0,1,0⟩,⟨3,1,1,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf294 leaf295 (by decide +kernel)
theorem branch287 : Cone.Positive ⟨⟨9,10,10,5⟩,⟨6,6,5,3⟩,⟨1,0,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf293 branch286 (by decide +kernel)
theorem branch288 : Cone.Positive ⟨⟨9,5,10,5⟩,⟨6,3,5,3⟩,⟨1,0,1,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 1 3 1 1 1 leaf292 branch287 (by decide +kernel)
theorem branch289 : Cone.Positive ⟨⟨4,5,10,5⟩,⟨3,3,5,3⟩,⟨1,0,1,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 0 1 1 1 1 branch285 branch288 (by decide +kernel)
theorem branch290 : Cone.Positive ⟨⟨10,10,11,5⟩,⟨5,6,5,3⟩,⟨1,0,0,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf298 leaf299 (by decide +kernel)
theorem branch291 : Cone.Positive ⟨⟨10,5,11,5⟩,⟨5,3,5,3⟩,⟨1,0,0,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 1 3 1 1 1 leaf297 branch290 (by decide +kernel)
theorem branch292 : Cone.Positive ⟨⟨10,5,3,5⟩,⟨5,3,1,3⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 2 3 2 1 1 leaf296 branch291 (by decide +kernel)
theorem branch293 : Cone.Positive ⟨⟨4,5,3,5⟩,⟨3,3,1,3⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 0 2 1 2 1 branch289 branch292 (by decide +kernel)
theorem branch294 : Cone.Positive ⟨⟨4,1,3,5⟩,⟨3,1,1,3⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 1 2 2 1 1 branch281 branch293 (by decide +kernel)
theorem branch295 : Cone.Positive ⟨⟨18,9,10,10⟩,⟨11,6,5,5⟩,⟨3,1,1,1⟩,⟨3,2,1,3⟩⟩ :=
  splitC 2 3 1 1 2 leaf301 leaf302 (by decide +kernel)
theorem branch296 : Cone.Positive ⟨⟨4,9,10,10⟩,⟨3,6,5,5⟩,⟨1,1,1,1⟩,⟨1,2,1,3⟩⟩ :=
  splitC 0 2 2 1 1 leaf300 branch295 (by decide +kernel)
theorem branch297 : Cone.Positive ⟨⟨19,5,10,10⟩,⟨11,3,5,5⟩,⟨2,0,1,1⟩,⟨3,1,1,2⟩⟩ :=
  splitC 1 2 2 1 1 leaf304 leaf305 (by decide +kernel)
theorem branch298 : Cone.Positive ⟨⟨9,5,10,10⟩,⟨6,3,5,5⟩,⟨1,0,1,1⟩,⟨2,1,1,2⟩⟩ :=
  splitC 0 2 1 1 1 leaf303 branch297 (by decide +kernel)
theorem branch299 : Cone.Positive ⟨⟨9,5,10,10⟩,⟨6,3,5,5⟩,⟨1,0,1,1⟩,⟨2,1,1,3⟩⟩ :=
  splitC 2 3 1 1 2 branch298 leaf306 (by decide +kernel)
#print axioms branch150
end MAIS.O4.Dense.Pack

