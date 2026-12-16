import MAISO4Fans1
namespace MAIS.O4.Dense.Pack
set_option Elab.async false
theorem branch300 : Cone.Positive ⟨⟨4,5,10,10⟩,⟨3,3,5,5⟩,⟨1,0,1,1⟩,⟨1,1,1,3⟩⟩ :=
  splitC 0 1 1 1 1 branch296 branch299 (by decide +kernel)
theorem branch301 : Cone.Positive ⟨⟨10,20,10,42⟩,⟨5,11,5,21⟩,⟨1,1,1,1⟩,⟨2,3,1,9⟩⟩ :=
  splitC 2 3 4 1 1 leaf309 leaf310 (by decide +kernel)
theorem branch302 : Cone.Positive ⟨⟨10,5,10,42⟩,⟨5,3,5,21⟩,⟨1,0,1,1⟩,⟨2,1,1,9⟩⟩ :=
  splitC 1 2 2 1 1 leaf308 branch301 (by decide +kernel)
theorem branch303 : Cone.Positive ⟨⟨10,42,10,42⟩,⟨5,21,5,19⟩,⟨1,1,1,3⟩,⟨2,9,1,7⟩⟩ :=
  splitC 1 2 1 4 1 leaf311 leaf312 (by decide +kernel)
theorem branch304 : Cone.Positive ⟨⟨10,42,10,22⟩,⟨5,21,5,9⟩,⟨1,1,1,1⟩,⟨2,9,1,5⟩⟩ :=
  splitC 2 3 2 1 1 branch303 leaf313 (by decide +kernel)
theorem branch305 : Cone.Positive ⟨⟨10,5,10,22⟩,⟨5,3,5,9⟩,⟨1,0,1,1⟩,⟨2,1,1,5⟩⟩ :=
  splitC 1 3 4 1 1 branch302 branch304 (by decide +kernel)
theorem branch306 : Cone.Positive ⟨⟨10,5,10,22⟩,⟨5,3,5,9⟩,⟨1,0,1,1⟩,⟨3,1,1,5⟩⟩ :=
  splitC 0 2 1 1 2 leaf307 branch305 (by decide +kernel)
theorem branch307 : Cone.Positive ⟨⟨10,5,10,3⟩,⟨5,3,5,1⟩,⟨1,0,1,0⟩,⟨3,1,1,1⟩⟩ :=
  splitC 2 3 1 4 1 branch306 leaf314 (by decide +kernel)
theorem branch308 : Cone.Positive ⟨⟨4,5,10,3⟩,⟨3,3,5,1⟩,⟨1,0,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 2 1 branch300 branch307 (by decide +kernel)
theorem branch309 : Cone.Positive ⟨⟨21,42,11,11⟩,⟨10,21,5,5⟩,⟨1,1,0,0⟩,⟨3,5,1,2⟩⟩ :=
  splitC 2 3 1 1 1 leaf317 leaf318 (by decide +kernel)
theorem branch310 : Cone.Positive ⟨⟨21,20,11,11⟩,⟨10,11,5,5⟩,⟨1,1,0,0⟩,⟨3,3,1,2⟩⟩ :=
  splitC 1 2 1 2 1 leaf316 branch309 (by decide +kernel)
theorem branch311 : Cone.Positive ⟨⟨10,20,11,11⟩,⟨5,11,5,5⟩,⟨1,1,0,0⟩,⟨1,3,1,2⟩⟩ :=
  splitC 0 3 1 1 1 leaf315 branch310 (by decide +kernel)
theorem branch312 : Cone.Positive ⟨⟨42,21,11,11⟩,⟨21,11,5,5⟩,⟨1,0,0,0⟩,⟨5,3,1,2⟩⟩ :=
  splitC 2 3 1 1 1 leaf321 leaf322 (by decide +kernel)
theorem branch313 : Cone.Positive ⟨⟨20,21,11,11⟩,⟨11,11,5,5⟩,⟨1,0,0,0⟩,⟨3,3,1,2⟩⟩ :=
  splitC 0 2 1 2 1 leaf320 branch312 (by decide +kernel)
theorem branch314 : Cone.Positive ⟨⟨20,5,11,11⟩,⟨11,3,5,5⟩,⟨1,0,0,0⟩,⟨3,1,1,2⟩⟩ :=
  splitC 1 2 2 1 1 leaf319 branch313 (by decide +kernel)
theorem branch315 : Cone.Positive ⟨⟨10,5,11,11⟩,⟨5,3,5,5⟩,⟨1,0,0,0⟩,⟨1,1,1,2⟩⟩ :=
  splitC 0 1 1 2 1 branch311 branch314 (by decide +kernel)
theorem branch316 : Cone.Positive ⟨⟨21,11,11,22⟩,⟨10,5,5,9⟩,⟨1,0,0,1⟩,⟨3,2,1,3⟩⟩ :=
  splitC 1 2 1 1 1 leaf324 leaf325 (by decide +kernel)
theorem branch317 : Cone.Positive ⟨⟨10,11,11,22⟩,⟨5,5,5,9⟩,⟨1,0,0,1⟩,⟨1,2,1,3⟩⟩ :=
  splitC 0 1 1 1 1 leaf323 branch316 (by decide +kernel)
theorem branch318 : Cone.Positive ⟨⟨22,11,11,23⟩,⟨9,5,5,9⟩,⟨1,0,0,0⟩,⟨3,2,1,3⟩⟩ :=
  splitC 1 2 1 1 1 leaf326 leaf327 (by decide +kernel)
theorem branch319 : Cone.Positive ⟨⟨22,11,11,6⟩,⟨9,5,5,2⟩,⟨1,0,0,0⟩,⟨3,2,1,1⟩⟩ :=
  splitC 2 3 1 2 1 branch318 leaf328 (by decide +kernel)
theorem branch320 : Cone.Positive ⟨⟨10,11,11,6⟩,⟨5,5,5,2⟩,⟨1,0,0,0⟩,⟨1,2,1,1⟩⟩ :=
  splitC 0 3 1 2 1 branch317 branch319 (by decide +kernel)
theorem branch321 : Cone.Positive ⟨⟨10,5,11,6⟩,⟨5,3,5,2⟩,⟨1,0,0,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 1 3 1 1 1 branch315 branch320 (by decide +kernel)
theorem branch322 : Cone.Positive ⟨⟨46,23,46,6⟩,⟨17,9,17,2⟩,⟨1,0,1,0⟩,⟨7,3,5,1⟩⟩ :=
  splitC 2 3 1 8 1 leaf333 leaf334 (by decide +kernel)
theorem branch323 : Cone.Positive ⟨⟨22,23,46,6⟩,⟨9,9,17,2⟩,⟨1,0,1,0⟩,⟨3,3,5,1⟩⟩ :=
  splitC 0 3 1 4 1 leaf332 branch322 (by decide +kernel)
theorem branch324 : Cone.Positive ⟨⟨22,11,46,6⟩,⟨9,5,17,2⟩,⟨1,0,1,0⟩,⟨3,1,5,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf331 branch323 (by decide +kernel)
theorem branch325 : Cone.Positive ⟨⟨22,11,22,6⟩,⟨9,5,9,2⟩,⟨1,0,1,0⟩,⟨3,1,1,1⟩⟩ :=
  splitC 2 3 1 4 1 leaf330 branch324 (by decide +kernel)
theorem branch326 : Cone.Positive ⟨⟨10,11,22,6⟩,⟨5,5,9,2⟩,⟨1,0,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf329 branch325 (by decide +kernel)
theorem branch327 : Cone.Positive ⟨⟨46,23,24,6⟩,⟨17,9,8,2⟩,⟨1,0,0,0⟩,⟨5,3,3,1⟩⟩ :=
  splitC 0 3 1 8 1 leaf339 leaf340 (by decide +kernel)
theorem branch328 : Cone.Positive ⟨⟨46,23,12,6⟩,⟨17,9,4,2⟩,⟨1,0,0,0⟩,⟨5,3,1,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf338 branch327 (by decide +kernel)
theorem branch329 : Cone.Positive ⟨⟨46,11,12,6⟩,⟨17,5,4,2⟩,⟨1,0,0,0⟩,⟨5,1,1,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf337 branch328 (by decide +kernel)
theorem branch330 : Cone.Positive ⟨⟨22,11,12,6⟩,⟨9,5,4,2⟩,⟨1,0,0,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 4 1 leaf336 branch329 (by decide +kernel)
theorem branch331 : Cone.Positive ⟨⟨22,11,3,6⟩,⟨9,5,1,2⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 2 3 2 1 1 leaf335 branch330 (by decide +kernel)
theorem branch332 : Cone.Positive ⟨⟨10,11,3,6⟩,⟨5,5,1,2⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 0 2 1 4 1 branch326 branch331 (by decide +kernel)
theorem branch333 : Cone.Positive ⟨⟨10,5,3,6⟩,⟨5,3,1,2⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 1 2 1 2 1 branch321 branch332 (by decide +kernel)
theorem branch334 : Cone.Positive ⟨⟨10,20,11,42⟩,⟨5,11,5,19⟩,⟨1,1,0,3⟩,⟨1,3,2,7⟩⟩ :=
  splitC 0 2 1 1 1 leaf341 leaf342 (by decide +kernel)
theorem branch335 : Cone.Positive ⟨⟨10,5,11,42⟩,⟨5,3,5,19⟩,⟨1,0,0,3⟩,⟨1,1,2,7⟩⟩ :=
  splitC 0 1 1 2 1 branch334 leaf343 (by decide +kernel)
theorem branch336 : Cone.Positive ⟨⟨10,5,11,22⟩,⟨5,3,5,9⟩,⟨1,0,0,1⟩,⟨1,1,2,5⟩⟩ :=
  splitC 0 3 2 1 1 branch335 leaf344 (by decide +kernel)
theorem branch337 : Cone.Positive ⟨⟨10,11,22,42⟩,⟨5,5,9,19⟩,⟨1,0,1,3⟩,⟨1,2,3,7⟩⟩ :=
  splitC 0 1 1 1 1 leaf345 leaf346 (by decide +kernel)
theorem branch338 : Cone.Positive ⟨⟨42,11,22,22⟩,⟨19,5,9,9⟩,⟨3,0,1,1⟩,⟨7,2,3,5⟩⟩ :=
  splitC 2 3 1 1 2 leaf347 leaf348 (by decide +kernel)
theorem branch339 : Cone.Positive ⟨⟨10,11,22,22⟩,⟨5,5,9,9⟩,⟨1,0,1,1⟩,⟨1,2,3,5⟩⟩ :=
  splitC 0 3 2 1 1 branch337 branch338 (by decide +kernel)
theorem branch340 : Cone.Positive ⟨⟨22,11,23,22⟩,⟨9,5,9,9⟩,⟨1,0,0,1⟩,⟨3,2,4,5⟩⟩ :=
  splitC 0 3 1 1 2 leaf349 leaf350 (by decide +kernel)
theorem branch341 : Cone.Positive ⟨⟨22,23,46,22⟩,⟨9,9,17,9⟩,⟨1,0,1,1⟩,⟨3,4,7,5⟩⟩ :=
  splitC 0 3 1 1 2 leaf351 leaf352 (by decide +kernel)
theorem branch342 : Cone.Positive ⟨⟨22,23,6,22⟩,⟨9,9,2,9⟩,⟨1,0,0,1⟩,⟨3,4,1,5⟩⟩ :=
  splitC 0 2 1 4 1 branch341 leaf353 (by decide +kernel)
theorem branch343 : Cone.Positive ⟨⟨22,11,6,22⟩,⟨9,5,2,9⟩,⟨1,0,0,1⟩,⟨3,2,1,5⟩⟩ :=
  splitC 1 2 1 2 1 branch340 branch342 (by decide +kernel)
theorem branch344 : Cone.Positive ⟨⟨10,11,6,22⟩,⟨5,5,2,9⟩,⟨1,0,0,1⟩,⟨1,2,1,5⟩⟩ :=
  splitC 0 2 1 2 1 branch339 branch343 (by decide +kernel)
theorem branch345 : Cone.Positive ⟨⟨10,5,6,22⟩,⟨5,3,2,9⟩,⟨1,0,0,1⟩,⟨1,1,1,5⟩⟩ :=
  splitC 1 2 1 1 1 branch336 branch344 (by decide +kernel)
theorem branch346 : Cone.Positive ⟨⟨10,5,6,3⟩,⟨5,3,2,1⟩,⟨1,0,0,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 4 1 branch345 leaf354 (by decide +kernel)
theorem branch347 : Cone.Positive ⟨⟨10,5,3,3⟩,⟨5,3,1,1⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 2 3 1 1 1 branch333 branch346 (by decide +kernel)
theorem branch348 : Cone.Positive ⟨⟨4,5,3,3⟩,⟨3,3,1,1⟩,⟨1,0,0,0⟩,⟨1,1,0,1⟩⟩ :=
  splitC 0 2 1 2 1 branch308 branch347 (by decide +kernel)
theorem branch349 : Cone.Positive ⟨⟨4,1,3,3⟩,⟨3,1,1,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 1 3 2 1 1 branch294 branch348 (by decide +kernel)
theorem branch350 : Cone.Positive ⟨⟨2,1,3,3⟩,⟨1,1,1,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 0 1 1 2 1 branch274 branch349 (by decide +kernel)
theorem branch351 : Cone.Positive ⟨⟨9,5,10,5⟩,⟨4,2,3,2⟩,⟨3,1,3,1⟩,⟨3,1,3,2⟩⟩ :=
  splitC 1 3 1 1 1 leaf356 leaf357 (by decide +kernel)
theorem branch352 : Cone.Positive ⟨⟨2,5,10,5⟩,⟨1,2,3,2⟩,⟨1,1,3,1⟩,⟨1,1,3,2⟩⟩ :=
  splitC 0 1 2 1 1 leaf355 branch351 (by decide +kernel)
theorem branch353 : Cone.Positive ⟨⟨10,5,11,5⟩,⟨3,2,3,2⟩,⟨3,1,2,1⟩,⟨3,1,3,2⟩⟩ :=
  splitC 1 3 1 1 1 leaf359 leaf360 (by decide +kernel)
theorem branch354 : Cone.Positive ⟨⟨10,5,6,5⟩,⟨3,2,1,2⟩,⟨3,1,1,1⟩,⟨3,1,1,2⟩⟩ :=
  splitC 2 3 1 1 1 leaf358 branch353 (by decide +kernel)
theorem branch355 : Cone.Positive ⟨⟨2,5,6,5⟩,⟨1,2,1,2⟩,⟨1,1,1,1⟩,⟨1,1,1,2⟩⟩ :=
  splitC 0 2 2 1 1 branch352 branch354 (by decide +kernel)
theorem branch356 : Cone.Positive ⟨⟨5,5,11,11⟩,⟨2,2,3,4⟩,⟨1,1,2,1⟩,⟨2,1,3,3⟩⟩ :=
  splitC 0 1 1 1 1 leaf361 leaf362 (by decide +kernel)
theorem branch357 : Cone.Positive ⟨⟨5,5,11,3⟩,⟨2,2,3,1⟩,⟨1,1,2,0⟩,⟨2,1,3,1⟩⟩ :=
  splitC 1 3 1 2 1 branch356 leaf363 (by decide +kernel)
theorem branch358 : Cone.Positive ⟨⟨11,5,6,3⟩,⟨3,2,1,1⟩,⟨2,1,1,0⟩,⟨3,1,1,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf364 leaf365 (by decide +kernel)
theorem branch359 : Cone.Positive ⟨⟨5,5,6,3⟩,⟨2,2,1,1⟩,⟨1,1,1,0⟩,⟨2,1,1,1⟩⟩ :=
  splitC 0 2 1 1 1 branch357 branch358 (by decide +kernel)
theorem branch360 : Cone.Positive ⟨⟨2,5,6,3⟩,⟨1,2,1,1⟩,⟨1,1,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 1 1 branch355 branch359 (by decide +kernel)
theorem branch361 : Cone.Positive ⟨⟨11,11,23,6⟩,⟨4,4,7,2⟩,⟨1,1,2,0⟩,⟨2,1,4,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf368 leaf369 (by decide +kernel)
theorem branch362 : Cone.Positive ⟨⟨11,11,11,6⟩,⟨4,4,3,2⟩,⟨1,1,2,0⟩,⟨2,1,2,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf367 branch361 (by decide +kernel)
theorem branch363 : Cone.Positive ⟨⟨5,11,11,6⟩,⟨2,4,3,2⟩,⟨1,1,2,0⟩,⟨1,1,2,1⟩⟩ :=
  splitC 0 3 1 1 1 leaf366 branch362 (by decide +kernel)
theorem branch364 : Cone.Positive ⟨⟨23,11,23,6⟩,⟨7,4,7,2⟩,⟨2,1,2,0⟩,⟨4,1,3,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf372 leaf373 (by decide +kernel)
theorem branch365 : Cone.Positive ⟨⟨23,11,12,6⟩,⟨7,4,3,2⟩,⟨2,1,1,0⟩,⟨4,1,2,1⟩⟩ :=
  splitC 1 2 1 1 1 branch364 leaf374 (by decide +kernel)
theorem branch366 : Cone.Positive ⟨⟨11,11,12,6⟩,⟨3,4,3,2⟩,⟨2,1,1,0⟩,⟨2,1,2,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf371 branch365 (by decide +kernel)
theorem branch367 : Cone.Positive ⟨⟨11,11,6,6⟩,⟨3,4,1,2⟩,⟨2,1,1,0⟩,⟨2,1,1,1⟩⟩ :=
  splitC 2 3 1 1 1 leaf370 branch366 (by decide +kernel)
theorem branch368 : Cone.Positive ⟨⟨5,11,6,6⟩,⟨2,4,1,2⟩,⟨1,1,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 2 1 1 1 branch363 branch367 (by decide +kernel)
theorem branch369 : Cone.Positive ⟨⟨23,12,24,6⟩,⟨8,4,7,2⟩,⟨1,0,1,0⟩,⟨3,1,3,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf378 leaf379 (by decide +kernel)
theorem branch370 : Cone.Positive ⟨⟨23,12,12,6⟩,⟨8,4,3,2⟩,⟨1,0,1,0⟩,⟨3,1,1,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf377 branch369 (by decide +kernel)
theorem branch371 : Cone.Positive ⟨⟨11,12,12,6⟩,⟨4,4,3,2⟩,⟨1,0,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf376 branch370 (by decide +kernel)
theorem branch372 : Cone.Positive ⟨⟨11,3,12,6⟩,⟨4,1,3,2⟩,⟨1,0,1,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 1 3 2 1 1 leaf375 branch371 (by decide +kernel)
theorem branch373 : Cone.Positive ⟨⟨23,12,23,6⟩,⟨8,3,7,2⟩,⟨1,1,2,0⟩,⟨3,1,3,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf382 leaf383 (by decide +kernel)
theorem branch374 : Cone.Positive ⟨⟨11,12,23,6⟩,⟨4,3,7,2⟩,⟨1,1,2,0⟩,⟨1,1,3,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf381 branch373 (by decide +kernel)
theorem branch375 : Cone.Positive ⟨⟨23,12,12,6⟩,⟨7,3,3,2⟩,⟨2,1,1,0⟩,⟨3,1,2,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf384 leaf385 (by decide +kernel)
theorem branch376 : Cone.Positive ⟨⟨11,12,12,6⟩,⟨4,3,3,2⟩,⟨1,1,1,0⟩,⟨1,1,2,1⟩⟩ :=
  splitC 0 2 1 1 1 branch374 branch375 (by decide +kernel)
theorem branch377 : Cone.Positive ⟨⟨11,12,6,6⟩,⟨4,3,1,2⟩,⟨1,1,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 2 3 1 1 1 leaf380 branch376 (by decide +kernel)
theorem branch378 : Cone.Positive ⟨⟨11,3,6,6⟩,⟨4,1,1,2⟩,⟨1,0,1,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 1 2 2 1 1 branch372 branch377 (by decide +kernel)
theorem branch379 : Cone.Positive ⟨⟨5,3,6,6⟩,⟨2,1,1,2⟩,⟨1,0,1,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 0 1 1 2 1 branch368 branch378 (by decide +kernel)
theorem branch380 : Cone.Positive ⟨⟨5,6,6,3⟩,⟨2,2,1,1⟩,⟨1,0,1,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf386 leaf387 (by decide +kernel)
theorem branch381 : Cone.Positive ⟨⟨5,3,6,3⟩,⟨2,1,1,1⟩,⟨1,0,1,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 1 3 1 1 1 branch379 branch380 (by decide +kernel)
theorem branch382 : Cone.Positive ⟨⟨2,3,6,3⟩,⟨1,1,1,1⟩,⟨1,0,1,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 0 1 1 1 1 branch360 branch381 (by decide +kernel)
theorem branch383 : Cone.Positive ⟨⟨12,3,7,7⟩,⟨3,1,1,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 1 3 2 1 1 leaf389 leaf390 (by decide +kernel)
theorem branch384 : Cone.Positive ⟨⟨6,3,7,7⟩,⟨1,1,1,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 0 1 1 2 1 leaf388 branch383 (by decide +kernel)
theorem branch385 : Cone.Positive ⟨⟨6,3,1,7⟩,⟨1,1,0,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 1 2 1 4 1 branch384 leaf391 (by decide +kernel)
theorem branch386 : Cone.Positive ⟨⟨12,12,25,6⟩,⟨3,3,6,2⟩,⟨1,1,1,0⟩,⟨2,1,4,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf394 leaf395 (by decide +kernel)
theorem branch387 : Cone.Positive ⟨⟨12,12,13,6⟩,⟨3,3,2,2⟩,⟨1,1,1,0⟩,⟨2,1,2,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf393 branch386 (by decide +kernel)
theorem branch388 : Cone.Positive ⟨⟨6,12,13,6⟩,⟨1,3,2,2⟩,⟨1,1,1,0⟩,⟨1,1,2,1⟩⟩ :=
  splitC 0 3 1 1 1 leaf392 branch387 (by decide +kernel)
theorem branch389 : Cone.Positive ⟨⟨25,12,25,6⟩,⟨6,3,6,2⟩,⟨1,1,1,0⟩,⟨4,1,3,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf398 leaf399 (by decide +kernel)
theorem branch390 : Cone.Positive ⟨⟨25,12,13,6⟩,⟨6,3,3,2⟩,⟨1,1,0,0⟩,⟨4,1,2,1⟩⟩ :=
  splitC 1 2 1 1 1 branch389 leaf400 (by decide +kernel)
theorem branch391 : Cone.Positive ⟨⟨13,12,13,6⟩,⟨2,3,3,2⟩,⟨1,1,0,0⟩,⟨2,1,2,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf397 branch390 (by decide +kernel)
theorem branch392 : Cone.Positive ⟨⟨13,12,7,6⟩,⟨2,3,1,2⟩,⟨1,1,0,0⟩,⟨2,1,1,1⟩⟩ :=
  splitC 2 3 1 1 1 leaf396 branch391 (by decide +kernel)
theorem branch393 : Cone.Positive ⟨⟨6,12,7,6⟩,⟨1,3,1,2⟩,⟨1,1,0,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 2 1 1 1 branch388 branch392 (by decide +kernel)
theorem branch394 : Cone.Positive ⟨⟨24,12,25,6⟩,⟨7,4,7,2⟩,⟨1,0,0,0⟩,⟨3,1,3,1⟩⟩ :=
  splitC 1 3 1 2 1 leaf404 leaf405 (by decide +kernel)
theorem branch395 : Cone.Positive ⟨⟨24,12,13,6⟩,⟨7,4,3,2⟩,⟨1,0,0,0⟩,⟨3,1,1,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf403 branch394 (by decide +kernel)
theorem branch396 : Cone.Positive ⟨⟨12,12,13,6⟩,⟨3,4,3,2⟩,⟨1,0,0,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf402 branch395 (by decide +kernel)
theorem branch397 : Cone.Positive ⟨⟨12,3,13,6⟩,⟨3,1,3,2⟩,⟨1,0,0,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 1 3 2 1 1 leaf401 branch396 (by decide +kernel)
theorem branch398 : Cone.Positive ⟨⟨12,13,25,6⟩,⟨3,3,6,2⟩,⟨1,0,1,0⟩,⟨1,1,3,1⟩⟩ :=
  splitC 0 3 1 2 1 leaf407 leaf408 (by decide +kernel)
theorem branch399 : Cone.Positive ⟨⟨12,13,13,6⟩,⟨3,3,3,2⟩,⟨1,0,0,0⟩,⟨1,1,2,1⟩⟩ :=
  splitC 0 2 1 1 1 branch398 leaf409 (by decide +kernel)
theorem branch400 : Cone.Positive ⟨⟨12,13,7,6⟩,⟨3,3,1,2⟩,⟨1,0,0,0⟩,⟨1,1,1,1⟩⟩ :=
  splitC 2 3 1 1 1 leaf406 branch399 (by decide +kernel)
theorem branch401 : Cone.Positive ⟨⟨12,3,7,6⟩,⟨3,1,1,2⟩,⟨1,0,0,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 1 2 2 1 1 branch397 branch400 (by decide +kernel)
theorem branch402 : Cone.Positive ⟨⟨6,3,7,6⟩,⟨1,1,1,2⟩,⟨1,0,0,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 0 1 1 2 1 branch393 branch401 (by decide +kernel)
theorem branch403 : Cone.Positive ⟨⟨6,3,7,3⟩,⟨1,1,1,1⟩,⟨1,0,0,0⟩,⟨1,0,1,1⟩⟩ :=
  splitC 1 3 1 1 1 branch402 leaf410 (by decide +kernel)
theorem branch404 : Cone.Positive ⟨⟨6,3,1,3⟩,⟨1,1,0,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 2 3 4 1 1 branch385 branch403 (by decide +kernel)
theorem branch405 : Cone.Positive ⟨⟨2,3,1,3⟩,⟨1,1,0,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 0 2 1 4 1 branch382 branch404 (by decide +kernel)
theorem branch406 : Cone.Positive ⟨⟨2,1,1,3⟩,⟨1,1,0,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 1 2 1 2 1 branch350 branch405 (by decide +kernel)
theorem branch407 : Cone.Positive ⟨⟨2,1,1,1⟩,⟨1,1,0,1⟩,⟨1,0,0,0⟩,⟨1,0,0,1⟩⟩ :=
  splitC 2 3 2 1 1 branch406 leaf411 (by decide +kernel)
theorem branch408 : Cone.Positive ⟨⟨6,17,10,17⟩,⟨5,17,7,17⟩,⟨5,14,7,14⟩,⟨0,0,0,2⟩⟩ :=
  splitC 2 3 2 1 1 leaf430 leaf431 (by decide +kernel)
theorem branch409 : Cone.Positive ⟨⟨1,17,10,17⟩,⟨1,17,7,17⟩,⟨1,14,7,14⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 2 8 1 3 leaf429 branch408 (by decide +kernel)
theorem branch410 : Cone.Positive ⟨⟨17,19,10,17⟩,⟨17,16,7,17⟩,⟨14,13,7,14⟩,⟨0,0,0,2⟩⟩ :=
  splitC 2 3 2 1 1 leaf433 leaf434 (by decide +kernel)
theorem branch411 : Cone.Positive ⟨⟨17,3,10,17⟩,⟨17,3,7,17⟩,⟨14,2,7,14⟩,⟨0,0,0,2⟩⟩ :=
  splitC 1 2 3 1 1 leaf432 branch410 (by decide +kernel)
theorem branch412 : Cone.Positive ⟨⟨1,3,10,17⟩,⟨1,3,7,17⟩,⟨1,2,7,14⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 1 8 3 1 branch409 branch411 (by decide +kernel)
theorem branch413 : Cone.Positive ⟨⟨17,19,10,19⟩,⟨17,16,7,16⟩,⟨14,13,7,13⟩,⟨2,0,0,2⟩⟩ :=
  splitC 0 2 1 2 1 leaf436 leaf437 (by decide +kernel)
theorem branch414 : Cone.Positive ⟨⟨17,3,10,19⟩,⟨17,3,7,16⟩,⟨14,2,7,13⟩,⟨2,0,0,2⟩⟩ :=
  splitC 1 2 3 1 1 leaf435 branch413 (by decide +kernel)
theorem branch415 : Cone.Positive ⟨⟨17,3,10,9⟩,⟨17,3,7,9⟩,⟨14,2,7,6⟩,⟨2,0,0,2⟩⟩ :=
  splitC 2 3 1 1 1 branch414 leaf438 (by decide +kernel)
theorem branch416 : Cone.Positive ⟨⟨1,3,10,9⟩,⟨1,3,7,9⟩,⟨1,2,7,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 3 8 1 1 branch412 branch415 (by decide +kernel)
theorem branch417 : Cone.Positive ⟨⟨19,39,21,9⟩,⟨16,33,15,9⟩,⟨13,24,12,6⟩,⟨2,2,2,2⟩⟩ :=
  splitC 2 3 1 2 3 leaf442 leaf443 (by decide +kernel)
theorem branch418 : Cone.Positive ⟨⟨19,3,21,9⟩,⟨16,3,15,9⟩,⟨13,2,12,6⟩,⟨2,0,2,2⟩⟩ :=
  splitC 1 2 6 1 1 leaf441 branch417 (by decide +kernel)
theorem branch419 : Cone.Positive ⟨⟨10,3,21,9⟩,⟨7,3,15,9⟩,⟨7,2,12,6⟩,⟨0,0,2,2⟩⟩ :=
  splitC 0 3 1 1 1 leaf440 branch418 (by decide +kernel)
theorem branch420 : Cone.Positive ⟨⟨10,3,2,9⟩,⟨7,3,1,9⟩,⟨7,2,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 2 3 6 1 1 leaf439 branch419 (by decide +kernel)
theorem branch421 : Cone.Positive ⟨⟨1,3,2,9⟩,⟨1,3,1,9⟩,⟨1,2,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 2 4 3 1 branch416 branch420 (by decide +kernel)
theorem branch422 : Cone.Positive ⟨⟨3,19,11,9⟩,⟨3,19,8,9⟩,⟨2,10,5,6⟩,⟨0,2,0,2⟩⟩ :=
  splitC 2 3 1 1 1 leaf445 leaf446 (by decide +kernel)
theorem branch423 : Cone.Positive ⟨⟨3,5,11,9⟩,⟨3,5,8,9⟩,⟨2,2,5,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 1 3 2 1 1 leaf444 branch422 (by decide +kernel)
theorem branch424 : Cone.Positive ⟨⟨39,20,21,9⟩,⟨33,17,15,9⟩,⟨24,11,12,6⟩,⟨2,2,2,2⟩⟩ :=
  splitC 2 3 1 2 3 leaf450 leaf451 (by decide +kernel)
theorem branch425 : Cone.Positive ⟨⟨3,20,21,9⟩,⟨3,17,15,9⟩,⟨2,11,12,6⟩,⟨0,2,2,2⟩⟩ :=
  splitC 0 2 6 1 1 leaf449 branch424 (by decide +kernel)
theorem branch426 : Cone.Positive ⟨⟨3,11,21,9⟩,⟨3,8,15,9⟩,⟨2,5,12,6⟩,⟨0,0,2,2⟩⟩ :=
  splitC 1 3 1 1 1 leaf448 branch425 (by decide +kernel)
theorem branch427 : Cone.Positive ⟨⟨3,11,2,9⟩,⟨3,8,1,9⟩,⟨2,5,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 2 3 6 1 1 leaf447 branch426 (by decide +kernel)
theorem branch428 : Cone.Positive ⟨⟨3,5,2,9⟩,⟨3,5,1,9⟩,⟨2,2,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 1 2 1 3 1 branch423 branch427 (by decide +kernel)
theorem branch429 : Cone.Positive ⟨⟨1,5,2,9⟩,⟨1,5,1,9⟩,⟨1,2,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 1 4 1 3 branch421 branch428 (by decide +kernel)
theorem branch430 : Cone.Positive ⟨⟨9,19,11,11⟩,⟨9,19,8,8⟩,⟨6,10,5,5⟩,⟨2,2,0,2⟩⟩ :=
  splitC 0 2 1 1 1 leaf452 leaf453 (by decide +kernel)
theorem branch431 : Cone.Positive ⟨⟨9,5,11,11⟩,⟨9,5,8,8⟩,⟨6,2,5,5⟩,⟨2,0,0,2⟩⟩ :=
  splitC 0 1 1 2 1 branch430 leaf454 (by decide +kernel)
theorem branch432 : Cone.Positive ⟨⟨9,20,21,20⟩,⟨9,17,15,17⟩,⟨6,11,12,11⟩,⟨2,2,2,4⟩⟩ :=
  splitC 0 2 2 1 3 leaf455 leaf456 (by decide +kernel)
theorem branch433 : Cone.Positive ⟨⟨9,20,21,11⟩,⟨9,17,15,8⟩,⟨6,11,12,5⟩,⟨2,2,2,2⟩⟩ :=
  splitC 0 3 1 1 1 branch432 leaf457 (by decide +kernel)
theorem branch434 : Cone.Positive ⟨⟨9,11,21,11⟩,⟨9,8,15,8⟩,⟨6,5,12,5⟩,⟨2,0,2,2⟩⟩ :=
  splitC 0 1 1 1 1 branch433 leaf458 (by decide +kernel)
theorem branch435 : Cone.Positive ⟨⟨9,11,2,11⟩,⟨9,8,1,8⟩,⟨6,5,1,5⟩,⟨2,0,0,2⟩⟩ :=
  splitC 0 2 1 6 1 branch434 leaf459 (by decide +kernel)
theorem branch436 : Cone.Positive ⟨⟨9,5,2,11⟩,⟨9,5,1,8⟩,⟨6,2,1,5⟩,⟨2,0,0,2⟩⟩ :=
  splitC 1 2 1 3 1 branch431 branch435 (by decide +kernel)
theorem branch437 : Cone.Positive ⟨⟨9,5,11,5⟩,⟨9,5,8,5⟩,⟨6,2,5,2⟩,⟨2,0,2,2⟩⟩ :=
  splitC 1 3 1 1 2 leaf460 leaf461 (by decide +kernel)
theorem branch438 : Cone.Positive ⟨⟨9,5,2,5⟩,⟨9,5,1,5⟩,⟨6,2,1,2⟩,⟨2,0,0,2⟩⟩ :=
  splitC 2 3 3 1 1 branch436 branch437 (by decide +kernel)
theorem branch439 : Cone.Positive ⟨⟨1,5,2,5⟩,⟨1,5,1,5⟩,⟨1,2,1,2⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 3 4 1 1 branch429 branch438 (by decide +kernel)
theorem branch440 : Cone.Positive ⟨⟨5,11,4,5⟩,⟨5,11,3,5⟩,⟨2,2,1,2⟩,⟨0,2,0,2⟩⟩ :=
  splitC 2 3 3 2 1 leaf463 leaf464 (by decide +kernel)
theorem branch441 : Cone.Positive ⟨⟨5,1,4,5⟩,⟨5,1,3,5⟩,⟨2,0,1,2⟩,⟨0,0,0,2⟩⟩ :=
  splitC 1 3 6 1 1 leaf462 branch440 (by decide +kernel)
theorem branch442 : Cone.Positive ⟨⟨5,22,11,5⟩,⟨5,19,8,5⟩,⟨2,7,5,2⟩,⟨0,4,2,2⟩⟩ :=
  splitC 0 3 1 1 2 leaf467 leaf468 (by decide +kernel)
theorem branch443 : Cone.Positive ⟨⟨5,4,11,5⟩,⟨5,3,8,5⟩,⟨2,1,5,2⟩,⟨0,0,2,2⟩⟩ :=
  splitC 1 3 3 2 1 leaf466 branch442 (by decide +kernel)
theorem branch444 : Cone.Positive ⟨⟨5,4,2,5⟩,⟨5,3,1,5⟩,⟨2,1,1,2⟩,⟨0,0,0,2⟩⟩ :=
  splitC 2 3 3 1 1 leaf465 branch443 (by decide +kernel)
theorem branch445 : Cone.Positive ⟨⟨5,1,2,5⟩,⟨5,1,1,5⟩,⟨2,0,1,2⟩,⟨0,0,0,2⟩⟩ :=
  splitC 1 2 2 1 1 branch441 branch444 (by decide +kernel)
theorem branch446 : Cone.Positive ⟨⟨1,1,2,5⟩,⟨1,1,1,5⟩,⟨1,0,1,2⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 1 2 3 1 branch439 branch445 (by decide +kernel)
theorem branch447 : Cone.Positive ⟨⟨34,17,6,18⟩,⟨31,17,5,15⟩,⟨31,14,5,15⟩,⟨4,2,0,4⟩⟩ :=
  splitC 2 3 3 1 2 leaf470 leaf471 (by decide +kernel)
theorem branch448 : Cone.Positive ⟨⟨1,17,6,18⟩,⟨1,17,5,15⟩,⟨1,14,5,15⟩,⟨0,2,0,4⟩⟩ :=
  splitC 0 3 16 1 1 leaf469 branch447 (by decide +kernel)
theorem branch449 : Cone.Positive ⟨⟨18,17,37,18⟩,⟨15,17,31,15⟩,⟨15,14,28,15⟩,⟨2,2,2,4⟩⟩ :=
  splitC 2 3 1 2 1 leaf473 leaf474 (by decide +kernel)
#print axioms branch300
end MAIS.O4.Dense.Pack

