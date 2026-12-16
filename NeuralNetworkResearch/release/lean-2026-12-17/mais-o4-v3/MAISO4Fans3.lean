import MAISO4Fans2
namespace MAIS.O4.Dense.Pack
set_option Elab.async false
theorem branch450 : Cone.Positive ⟨⟨6,17,37,18⟩,⟨5,17,31,15⟩,⟨5,14,28,15⟩,⟨0,2,2,4⟩⟩ :=
  splitC 0 3 3 1 2 leaf472 branch449 (by decide +kernel)
theorem branch451 : Cone.Positive ⟨⟨18,37,38,18⟩,⟨15,31,29,15⟩,⟨15,28,29,15⟩,⟨2,2,4,4⟩⟩ :=
  splitC 1 3 1 2 1 leaf477 leaf478 (by decide +kernel)
theorem branch452 : Cone.Positive ⟨⟨6,37,38,18⟩,⟨5,31,29,15⟩,⟨5,28,29,15⟩,⟨0,2,4,4⟩⟩ :=
  splitC 0 3 3 1 2 leaf476 branch451 (by decide +kernel)
theorem branch453 : Cone.Positive ⟨⟨6,37,10,18⟩,⟨5,31,7,15⟩,⟨5,28,7,15⟩,⟨0,2,0,4⟩⟩ :=
  splitC 2 3 2 1 1 leaf475 branch452 (by decide +kernel)
theorem branch454 : Cone.Positive ⟨⟨6,17,10,18⟩,⟨5,17,7,15⟩,⟨5,14,7,15⟩,⟨0,2,0,4⟩⟩ :=
  splitC 1 2 1 2 1 branch450 branch453 (by decide +kernel)
theorem branch455 : Cone.Positive ⟨⟨1,17,10,18⟩,⟨1,17,7,15⟩,⟨1,14,7,15⟩,⟨0,2,0,4⟩⟩ :=
  splitC 0 2 8 1 3 branch448 branch454 (by decide +kernel)
theorem branch456 : Cone.Positive ⟨⟨17,19,37,18⟩,⟨17,16,31,15⟩,⟨14,13,28,15⟩,⟨2,2,2,4⟩⟩ :=
  splitC 2 3 1 2 1 leaf480 leaf481 (by decide +kernel)
theorem branch457 : Cone.Positive ⟨⟨37,19,38,18⟩,⟨31,16,29,15⟩,⟨28,13,29,15⟩,⟨2,2,4,4⟩⟩ :=
  splitC 0 3 1 2 1 leaf483 leaf484 (by decide +kernel)
theorem branch458 : Cone.Positive ⟨⟨37,19,10,18⟩,⟨31,16,7,15⟩,⟨28,13,7,15⟩,⟨2,2,0,4⟩⟩ :=
  splitC 2 3 2 1 1 leaf482 branch457 (by decide +kernel)
theorem branch459 : Cone.Positive ⟨⟨17,19,10,18⟩,⟨17,16,7,15⟩,⟨14,13,7,15⟩,⟨2,2,0,4⟩⟩ :=
  splitC 0 2 1 2 1 branch456 branch458 (by decide +kernel)
theorem branch460 : Cone.Positive ⟨⟨17,9,10,18⟩,⟨17,9,7,15⟩,⟨14,6,7,15⟩,⟨2,2,0,4⟩⟩ :=
  splitC 1 2 1 1 1 leaf479 branch459 (by decide +kernel)
theorem branch461 : Cone.Positive ⟨⟨1,9,10,18⟩,⟨1,9,7,15⟩,⟨1,6,7,15⟩,⟨0,2,0,4⟩⟩ :=
  splitC 0 1 8 1 1 branch455 branch460 (by decide +kernel)
theorem branch462 : Cone.Positive ⟨⟨18,19,10,10⟩,⟨15,16,7,7⟩,⟨15,13,7,7⟩,⟨4,2,0,2⟩⟩ :=
  splitC 0 2 1 2 1 leaf486 leaf487 (by decide +kernel)
theorem branch463 : Cone.Positive ⟨⟨18,9,10,10⟩,⟨15,9,7,7⟩,⟨15,6,7,7⟩,⟨4,2,0,2⟩⟩ :=
  splitC 1 2 1 1 1 leaf485 branch462 (by decide +kernel)
theorem branch464 : Cone.Positive ⟨⟨18,9,10,10⟩,⟨15,9,7,7⟩,⟨15,6,7,7⟩,⟨4,2,0,4⟩⟩ :=
  splitC 2 3 1 1 2 branch463 leaf488 (by decide +kernel)
theorem branch465 : Cone.Positive ⟨⟨1,9,10,10⟩,⟨1,9,7,7⟩,⟨1,6,7,7⟩,⟨0,2,0,4⟩⟩ :=
  splitC 0 3 8 1 1 branch461 branch464 (by decide +kernel)
theorem branch466 : Cone.Positive ⟨⟨19,9,21,19⟩,⟨16,9,15,16⟩,⟨13,6,12,13⟩,⟨2,2,2,4⟩⟩ :=
  splitC 1 2 2 1 3 leaf490 leaf491 (by decide +kernel)
theorem branch467 : Cone.Positive ⟨⟨19,9,21,10⟩,⟨16,9,15,7⟩,⟨13,6,12,7⟩,⟨2,2,2,2⟩⟩ :=
  splitC 1 3 1 1 1 branch466 leaf492 (by decide +kernel)
theorem branch468 : Cone.Positive ⟨⟨10,9,21,10⟩,⟨7,9,15,7⟩,⟨7,6,12,7⟩,⟨0,2,2,2⟩⟩ :=
  splitC 0 1 1 1 1 leaf489 branch467 (by decide +kernel)
theorem branch469 : Cone.Positive ⟨⟨19,9,21,41⟩,⟨16,9,15,29⟩,⟨13,6,12,26⟩,⟨4,2,2,10⟩⟩ :=
  splitC 1 2 2 1 3 leaf494 leaf495 (by decide +kernel)
theorem branch470 : Cone.Positive ⟨⟨10,9,21,41⟩,⟨7,9,15,29⟩,⟨7,6,12,26⟩,⟨2,2,2,10⟩⟩ :=
  splitC 0 1 1 1 1 leaf493 branch469 (by decide +kernel)
theorem branch471 : Cone.Positive ⟨⟨10,9,21,10⟩,⟨7,9,15,7⟩,⟨7,6,12,7⟩,⟨2,2,2,4⟩⟩ :=
  splitC 2 3 1 2 1 branch470 leaf496 (by decide +kernel)
theorem branch472 : Cone.Positive ⟨⟨10,9,21,10⟩,⟨7,9,15,7⟩,⟨7,6,12,7⟩,⟨0,2,2,4⟩⟩ :=
  splitC 0 3 1 1 2 branch468 branch471 (by decide +kernel)
theorem branch473 : Cone.Positive ⟨⟨10,41,22,10⟩,⟨7,29,13,7⟩,⟨7,26,13,7⟩,⟨2,10,4,4⟩⟩ :=
  splitC 2 3 1 2 3 leaf500 leaf501 (by decide +kernel)
theorem branch474 : Cone.Positive ⟨⟨10,21,22,10⟩,⟨7,15,13,7⟩,⟨7,12,13,7⟩,⟨2,2,4,4⟩⟩ :=
  splitC 1 3 1 2 1 leaf499 branch473 (by decide +kernel)
theorem branch475 : Cone.Positive ⟨⟨10,21,22,10⟩,⟨7,15,13,7⟩,⟨7,12,13,7⟩,⟨0,2,4,4⟩⟩ :=
  splitC 0 3 1 1 2 leaf498 branch474 (by decide +kernel)
theorem branch476 : Cone.Positive ⟨⟨10,21,2,10⟩,⟨7,15,1,7⟩,⟨7,12,1,7⟩,⟨0,2,0,4⟩⟩ :=
  splitC 2 3 6 1 1 leaf497 branch475 (by decide +kernel)
theorem branch477 : Cone.Positive ⟨⟨10,9,2,10⟩,⟨7,9,1,7⟩,⟨7,6,1,7⟩,⟨0,2,0,4⟩⟩ :=
  splitC 1 2 1 6 1 branch472 branch476 (by decide +kernel)
theorem branch478 : Cone.Positive ⟨⟨1,9,2,10⟩,⟨1,9,1,7⟩,⟨1,6,1,7⟩,⟨0,2,0,4⟩⟩ :=
  splitC 0 2 4 3 1 branch465 branch477 (by decide +kernel)
theorem branch479 : Cone.Positive ⟨⟨9,20,21,41⟩,⟨9,17,15,29⟩,⟨6,11,12,26⟩,⟨2,4,2,10⟩⟩ :=
  splitC 0 2 2 1 3 leaf503 leaf504 (by decide +kernel)
theorem branch480 : Cone.Positive ⟨⟨9,11,21,41⟩,⟨9,8,15,29⟩,⟨6,5,12,26⟩,⟨2,2,2,10⟩⟩ :=
  splitC 0 1 1 1 1 branch479 leaf505 (by decide +kernel)
theorem branch481 : Cone.Positive ⟨⟨9,11,21,10⟩,⟨9,8,15,7⟩,⟨6,5,12,7⟩,⟨2,2,2,4⟩⟩ :=
  splitC 2 3 1 2 1 branch480 leaf506 (by decide +kernel)
theorem branch482 : Cone.Positive ⟨⟨41,7,22,10⟩,⟨29,5,13,7⟩,⟨26,4,13,7⟩,⟨10,2,4,4⟩⟩ :=
  splitC 2 3 1 2 3 leaf510 leaf511 (by decide +kernel)
theorem branch483 : Cone.Positive ⟨⟨41,11,22,10⟩,⟨29,8,13,7⟩,⟨26,5,13,7⟩,⟨10,2,4,4⟩⟩ :=
  splitC 1 3 1 1 3 leaf509 branch482 (by decide +kernel)
theorem branch484 : Cone.Positive ⟨⟨21,11,22,10⟩,⟨15,8,13,7⟩,⟨12,5,13,7⟩,⟨2,2,4,4⟩⟩ :=
  splitC 0 3 1 2 1 leaf508 branch483 (by decide +kernel)
theorem branch485 : Cone.Positive ⟨⟨21,11,2,10⟩,⟨15,8,1,7⟩,⟨12,5,1,7⟩,⟨2,2,0,4⟩⟩ :=
  splitC 2 3 6 1 1 leaf507 branch484 (by decide +kernel)
theorem branch486 : Cone.Positive ⟨⟨9,11,2,10⟩,⟨9,8,1,7⟩,⟨6,5,1,7⟩,⟨2,2,0,4⟩⟩ :=
  splitC 0 2 1 6 1 branch481 branch485 (by decide +kernel)
theorem branch487 : Cone.Positive ⟨⟨9,5,2,10⟩,⟨9,5,1,7⟩,⟨6,2,1,7⟩,⟨2,2,0,4⟩⟩ :=
  splitC 1 2 1 3 1 leaf502 branch486 (by decide +kernel)
theorem branch488 : Cone.Positive ⟨⟨1,5,2,10⟩,⟨1,5,1,7⟩,⟨1,2,1,7⟩,⟨0,2,0,4⟩⟩ :=
  splitC 0 1 4 1 1 branch478 branch487 (by decide +kernel)
theorem branch489 : Cone.Positive ⟨⟨1,5,2,1⟩,⟨1,5,1,1⟩,⟨1,2,1,1⟩,⟨0,2,0,1⟩⟩ :=
  splitC 2 3 3 4 1 branch488 leaf512 (by decide +kernel)
theorem branch490 : Cone.Positive ⟨⟨1,1,2,1⟩,⟨1,1,1,1⟩,⟨1,0,1,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 1 3 3 2 1 branch446 branch489 (by decide +kernel)
theorem branch491 : Cone.Positive ⟨⟨16,3,5,15⟩,⟨19,3,7,21⟩,⟨13,2,4,12⟩,⟨0,0,0,2⟩⟩ :=
  splitC 1 3 6 1 1 leaf515 leaf516 (by decide +kernel)
theorem branch492 : Cone.Positive ⟨⟨7,3,5,15⟩,⟨10,3,7,21⟩,⟨7,2,4,12⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 1 1 3 1 leaf514 branch491 (by decide +kernel)
theorem branch493 : Cone.Positive ⟨⟨7,3,1,15⟩,⟨10,3,2,21⟩,⟨7,2,1,12⟩,⟨0,0,0,2⟩⟩ :=
  splitC 1 2 1 2 1 branch492 leaf517 (by decide +kernel)
theorem branch494 : Cone.Positive ⟨⟨16,3,15,16⟩,⟨19,3,21,19⟩,⟨13,2,12,13⟩,⟨0,0,2,2⟩⟩ :=
  splitC 1 2 6 1 1 leaf519 leaf520 (by decide +kernel)
theorem branch495 : Cone.Positive ⟨⟨7,3,15,16⟩,⟨10,3,21,19⟩,⟨7,2,12,13⟩,⟨0,0,2,2⟩⟩ :=
  splitC 0 1 1 3 1 leaf518 branch494 (by decide +kernel)
theorem branch496 : Cone.Positive ⟨⟨16,3,15,9⟩,⟨19,3,21,9⟩,⟨13,2,12,6⟩,⟨2,0,2,2⟩⟩ :=
  splitC 1 2 6 1 1 leaf521 leaf522 (by decide +kernel)
theorem branch497 : Cone.Positive ⟨⟨7,3,15,9⟩,⟨10,3,21,9⟩,⟨7,2,12,6⟩,⟨0,0,2,2⟩⟩ :=
  splitC 0 3 1 1 1 branch495 branch496 (by decide +kernel)
theorem branch498 : Cone.Positive ⟨⟨7,3,1,9⟩,⟨10,3,2,9⟩,⟨7,2,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 2 3 6 1 1 branch493 branch497 (by decide +kernel)
theorem branch499 : Cone.Positive ⟨⟨1,3,1,9⟩,⟨1,3,2,9⟩,⟨1,2,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 2 4 3 1 leaf513 branch498 (by decide +kernel)
theorem branch500 : Cone.Positive ⟨⟨3,17,5,15⟩,⟨3,20,7,21⟩,⟨2,11,4,12⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 3 6 1 1 leaf524 leaf525 (by decide +kernel)
theorem branch501 : Cone.Positive ⟨⟨3,8,5,15⟩,⟨3,11,7,21⟩,⟨2,5,4,12⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 1 3 1 1 branch500 leaf526 (by decide +kernel)
theorem branch502 : Cone.Positive ⟨⟨3,8,1,15⟩,⟨3,11,2,21⟩,⟨2,5,1,12⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 2 1 2 1 branch501 leaf527 (by decide +kernel)
theorem branch503 : Cone.Positive ⟨⟨3,17,15,17⟩,⟨3,20,21,20⟩,⟨2,11,12,11⟩,⟨0,0,2,2⟩⟩ :=
  splitC 0 2 6 1 1 leaf528 leaf529 (by decide +kernel)
theorem branch504 : Cone.Positive ⟨⟨3,8,15,17⟩,⟨3,11,21,20⟩,⟨2,5,12,11⟩,⟨0,0,2,2⟩⟩ :=
  splitC 0 1 3 1 1 branch503 leaf530 (by decide +kernel)
theorem branch505 : Cone.Positive ⟨⟨3,17,15,9⟩,⟨3,20,21,9⟩,⟨2,11,12,6⟩,⟨0,2,2,2⟩⟩ :=
  splitC 0 2 6 1 1 leaf531 leaf532 (by decide +kernel)
theorem branch506 : Cone.Positive ⟨⟨3,8,15,9⟩,⟨3,11,21,9⟩,⟨2,5,12,6⟩,⟨0,0,2,2⟩⟩ :=
  splitC 1 3 1 1 1 branch504 branch505 (by decide +kernel)
theorem branch507 : Cone.Positive ⟨⟨3,8,1,9⟩,⟨3,11,2,9⟩,⟨2,5,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 2 3 6 1 1 branch502 branch506 (by decide +kernel)
theorem branch508 : Cone.Positive ⟨⟨3,5,1,9⟩,⟨3,5,2,9⟩,⟨2,2,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 1 2 1 3 1 leaf523 branch507 (by decide +kernel)
theorem branch509 : Cone.Positive ⟨⟨1,5,1,9⟩,⟨1,5,2,9⟩,⟨1,2,1,6⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 1 4 1 3 branch499 branch508 (by decide +kernel)
theorem branch510 : Cone.Positive ⟨⟨9,5,1,8⟩,⟨9,5,2,11⟩,⟨6,2,1,5⟩,⟨2,0,0,2⟩⟩ :=
  splitC 1 2 1 3 1 leaf533 leaf534 (by decide +kernel)
theorem branch511 : Cone.Positive ⟨⟨9,5,1,5⟩,⟨9,5,2,5⟩,⟨6,2,1,2⟩,⟨2,0,0,2⟩⟩ :=
  splitC 2 3 3 1 1 branch510 leaf535 (by decide +kernel)
theorem branch512 : Cone.Positive ⟨⟨1,5,1,5⟩,⟨1,5,2,5⟩,⟨1,2,1,2⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 3 4 1 1 branch509 branch511 (by decide +kernel)
theorem branch513 : Cone.Positive ⟨⟨5,3,1,8⟩,⟨5,4,2,11⟩,⟨2,1,1,5⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 2 1 3 1 leaf537 leaf538 (by decide +kernel)
theorem branch514 : Cone.Positive ⟨⟨5,3,1,5⟩,⟨5,4,2,5⟩,⟨2,1,1,2⟩,⟨0,0,0,2⟩⟩ :=
  splitC 2 3 3 1 1 branch513 leaf539 (by decide +kernel)
theorem branch515 : Cone.Positive ⟨⟨5,1,1,5⟩,⟨5,1,2,5⟩,⟨2,0,1,2⟩,⟨0,0,0,2⟩⟩ :=
  splitC 1 2 2 1 1 leaf536 branch514 (by decide +kernel)
theorem branch516 : Cone.Positive ⟨⟨1,1,1,5⟩,⟨1,1,2,5⟩,⟨1,0,1,2⟩,⟨0,0,0,2⟩⟩ :=
  splitC 0 1 2 3 1 branch512 branch515 (by decide +kernel)
theorem branch517 : Cone.Positive ⟨⟨1,1,1,1⟩,⟨1,1,2,1⟩,⟨1,0,1,1⟩,⟨0,0,0,1⟩⟩ :=
  splitC 1 3 3 2 1 branch516 leaf540 (by decide +kernel)
theorem branch518 : Cone.Positive ⟨⟨7,20,11,11⟩,⟨5,17,8,8⟩,⟨4,11,5,5⟩,⟨2,8,2,5⟩⟩ :=
  splitC 2 3 1 1 1 leaf544 leaf545 (by decide +kernel)
theorem branch519 : Cone.Positive ⟨⟨10,20,11,11⟩,⟨7,17,8,8⟩,⟨7,11,5,5⟩,⟨4,8,2,5⟩⟩ :=
  splitC 0 2 1 1 3 leaf543 branch518 (by decide +kernel)
theorem branch520 : Cone.Positive ⟨⟨20,7,11,11⟩,⟨17,6,8,8⟩,⟨11,3,5,5⟩,⟨8,2,2,5⟩⟩ :=
  splitC 2 3 1 1 1 leaf547 leaf548 (by decide +kernel)
theorem branch521 : Cone.Positive ⟨⟨20,5,11,11⟩,⟨17,5,8,8⟩,⟨11,2,5,5⟩,⟨8,2,2,5⟩⟩ :=
  splitC 1 2 2 1 3 leaf546 branch520 (by decide +kernel)
theorem branch522 : Cone.Positive ⟨⟨10,5,11,11⟩,⟨7,5,8,8⟩,⟨7,2,5,5⟩,⟨4,2,2,5⟩⟩ :=
  splitC 0 1 1 2 1 branch519 branch521 (by decide +kernel)
theorem branch523 : Cone.Positive ⟨⟨7,11,11,23⟩,⟨5,8,8,14⟩,⟨4,5,5,11⟩,⟨2,5,2,8⟩⟩ :=
  splitC 1 2 1 1 1 leaf550 leaf551 (by decide +kernel)
theorem branch524 : Cone.Positive ⟨⟨10,11,11,23⟩,⟨7,8,8,14⟩,⟨7,5,5,11⟩,⟨4,5,2,8⟩⟩ :=
  splitC 0 2 1 1 3 leaf549 branch523 (by decide +kernel)
theorem branch525 : Cone.Positive ⟨⟨10,11,11,2⟩,⟨7,8,8,1⟩,⟨7,5,5,1⟩,⟨4,5,2,1⟩⟩ :=
  splitC 2 3 1 6 1 branch524 leaf552 (by decide +kernel)
theorem branch526 : Cone.Positive ⟨⟨10,5,11,2⟩,⟨7,5,8,1⟩,⟨7,2,5,1⟩,⟨4,2,2,1⟩⟩ :=
  splitC 1 3 1 3 1 branch522 branch525 (by decide +kernel)
theorem branch527 : Cone.Positive ⟨⟨10,7,22,22⟩,⟨7,5,13,13⟩,⟨7,4,13,13⟩,⟨4,2,4,7⟩⟩ :=
  splitC 0 2 2 1 3 leaf553 leaf554 (by decide +kernel)
theorem branch528 : Cone.Positive ⟨⟨10,7,22,4⟩,⟨7,5,13,2⟩,⟨7,4,13,2⟩,⟨4,2,4,1⟩⟩ :=
  splitC 0 3 1 3 1 branch527 leaf555 (by decide +kernel)
theorem branch529 : Cone.Positive ⟨⟨10,11,22,4⟩,⟨7,8,13,2⟩,⟨7,5,13,2⟩,⟨4,2,4,1⟩⟩ :=
  splitC 0 1 1 1 3 branch528 leaf556 (by decide +kernel)
theorem branch530 : Cone.Positive ⟨⟨10,11,2,4⟩,⟨7,8,1,2⟩,⟨7,5,1,2⟩,⟨4,2,0,1⟩⟩ :=
  splitC 0 2 1 6 1 branch529 leaf557 (by decide +kernel)
theorem branch531 : Cone.Positive ⟨⟨10,11,4,23⟩,⟨7,8,2,14⟩,⟨7,5,2,11⟩,⟨4,2,1,8⟩⟩ :=
  splitC 0 1 1 1 3 leaf558 leaf559 (by decide +kernel)
theorem branch532 : Cone.Positive ⟨⟨22,23,4,22⟩,⟨13,14,2,13⟩,⟨13,11,2,13⟩,⟨7,8,1,10⟩⟩ :=
  splitC 2 3 6 1 1 leaf561 leaf562 (by decide +kernel)
theorem branch533 : Cone.Positive ⟨⟨10,23,4,22⟩,⟨7,14,2,13⟩,⟨7,11,2,13⟩,⟨4,8,1,10⟩⟩ :=
  splitC 0 2 1 3 1 leaf560 branch532 (by decide +kernel)
theorem branch534 : Cone.Positive ⟨⟨22,23,4,8⟩,⟨13,14,2,4⟩,⟨13,11,2,4⟩,⟨10,8,1,3⟩⟩ :=
  splitC 0 2 1 6 1 leaf563 leaf564 (by decide +kernel)
theorem branch535 : Cone.Positive ⟨⟨22,23,4,2⟩,⟨13,14,2,1⟩,⟨13,11,2,1⟩,⟨10,8,1,1⟩⟩ :=
  splitC 2 3 1 2 1 branch534 leaf565 (by decide +kernel)
theorem branch536 : Cone.Positive ⟨⟨10,23,4,2⟩,⟨7,14,2,1⟩,⟨7,11,2,1⟩,⟨4,8,1,1⟩⟩ :=
  splitC 0 3 1 6 1 branch533 branch535 (by decide +kernel)
theorem branch537 : Cone.Positive ⟨⟨10,11,4,2⟩,⟨7,8,2,1⟩,⟨7,5,2,1⟩,⟨4,2,1,1⟩⟩ :=
  splitC 1 3 1 6 1 branch531 branch536 (by decide +kernel)
theorem branch538 : Cone.Positive ⟨⟨10,11,2,2⟩,⟨7,8,1,1⟩,⟨7,5,1,1⟩,⟨4,2,0,1⟩⟩ :=
  splitC 2 3 1 1 1 branch530 branch537 (by decide +kernel)
theorem branch539 : Cone.Positive ⟨⟨10,5,2,2⟩,⟨7,5,1,1⟩,⟨7,2,1,1⟩,⟨4,2,0,1⟩⟩ :=
  splitC 1 2 1 3 1 branch526 branch538 (by decide +kernel)
theorem branch540 : Cone.Positive ⟨⟨1,5,2,2⟩,⟨1,5,1,1⟩,⟨1,2,1,1⟩,⟨1,2,0,1⟩⟩ :=
  splitC 0 2 4 3 1 leaf542 branch539 (by decide +kernel)
theorem branch541 : Cone.Positive ⟨⟨5,11,4,4⟩,⟨5,11,3,3⟩,⟨2,2,1,1⟩,⟨2,2,0,1⟩⟩ :=
  splitC 0 2 2 3 1 leaf566 leaf567 (by decide +kernel)
theorem branch542 : Cone.Positive ⟨⟨5,1,4,4⟩,⟨5,1,3,3⟩,⟨2,0,1,1⟩,⟨2,0,0,1⟩⟩ :=
  splitC 0 1 1 6 1 branch541 leaf568 (by decide +kernel)
theorem branch543 : Cone.Positive ⟨⟨5,4,11,4⟩,⟨5,3,8,3⟩,⟨2,1,5,1⟩,⟨2,0,2,1⟩⟩ :=
  splitC 0 1 2 3 1 leaf569 leaf570 (by decide +kernel)
theorem branch544 : Cone.Positive ⟨⟨11,4,2,4⟩,⟨8,3,1,3⟩,⟨5,1,1,1⟩,⟨2,0,0,1⟩⟩ :=
  splitC 2 3 2 1 1 leaf571 leaf572 (by decide +kernel)
theorem branch545 : Cone.Positive ⟨⟨5,4,2,4⟩,⟨5,3,1,3⟩,⟨2,1,1,1⟩,⟨2,0,0,1⟩⟩ :=
  splitC 0 2 1 3 1 branch543 branch544 (by decide +kernel)
theorem branch546 : Cone.Positive ⟨⟨5,1,2,4⟩,⟨5,1,1,3⟩,⟨2,0,1,1⟩,⟨2,0,0,1⟩⟩ :=
  splitC 1 2 2 1 1 branch542 branch545 (by decide +kernel)
theorem branch547 : Cone.Positive ⟨⟨7,23,11,11⟩,⟨6,17,8,8⟩,⟨3,8,5,5⟩,⟨2,8,2,5⟩⟩ :=
  splitC 2 3 1 1 1 leaf575 leaf576 (by decide +kernel)
theorem branch548 : Cone.Positive ⟨⟨7,4,11,11⟩,⟨6,3,8,8⟩,⟨3,1,5,5⟩,⟨2,1,2,5⟩⟩ :=
  splitC 1 3 3 1 1 leaf574 branch547 (by decide +kernel)
theorem branch549 : Cone.Positive ⟨⟨5,4,11,11⟩,⟨5,3,8,8⟩,⟨2,1,5,5⟩,⟨2,1,2,5⟩⟩ :=
  splitC 0 2 2 1 3 leaf573 branch548 (by decide +kernel)
theorem branch550 : Cone.Positive ⟨⟨11,23,11,8⟩,⟨8,17,8,5⟩,⟨5,8,5,3⟩,⟨5,8,2,3⟩⟩ :=
  splitC 0 2 1 1 1 leaf577 leaf578 (by decide +kernel)
theorem branch551 : Cone.Positive ⟨⟨11,4,11,8⟩,⟨8,3,8,5⟩,⟨5,1,5,3⟩,⟨5,1,2,3⟩⟩ :=
  splitC 0 1 1 3 1 branch550 leaf579 (by decide +kernel)
theorem branch552 : Cone.Positive ⟨⟨11,8,11,23⟩,⟨8,5,8,14⟩,⟨5,3,5,11⟩,⟨5,3,2,8⟩⟩ :=
  splitC 0 2 1 1 1 leaf580 leaf581 (by decide +kernel)
theorem branch553 : Cone.Positive ⟨⟨11,8,11,2⟩,⟨8,5,8,1⟩,⟨5,3,5,1⟩,⟨5,3,2,1⟩⟩ :=
  splitC 2 3 1 6 1 branch552 leaf582 (by decide +kernel)
theorem branch554 : Cone.Positive ⟨⟨11,4,11,2⟩,⟨8,3,8,1⟩,⟨5,1,5,1⟩,⟨5,1,2,1⟩⟩ :=
  splitC 1 3 1 2 1 branch551 branch553 (by decide +kernel)
theorem branch555 : Cone.Positive ⟨⟨5,4,11,2⟩,⟨5,3,8,1⟩,⟨2,1,5,1⟩,⟨2,1,2,1⟩⟩ :=
  splitC 0 3 1 3 1 branch549 branch554 (by decide +kernel)
theorem branch556 : Cone.Positive ⟨⟨11,4,2,4⟩,⟨8,3,1,2⟩,⟨5,1,1,2⟩,⟨2,1,0,1⟩⟩ :=
  splitC 1 2 1 2 1 leaf583 leaf584 (by decide +kernel)
theorem branch557 : Cone.Positive ⟨⟨11,8,4,8⟩,⟨8,5,2,5⟩,⟨5,3,2,3⟩,⟨2,2,1,3⟩⟩ :=
  splitC 0 3 2 3 1 leaf586 leaf587 (by decide +kernel)
theorem branch558 : Cone.Positive ⟨⟨11,4,4,8⟩,⟨8,3,2,5⟩,⟨5,1,2,3⟩,⟨2,1,1,3⟩⟩ :=
  splitC 1 2 1 1 1 leaf585 branch557 (by decide +kernel)
theorem branch559 : Cone.Positive ⟨⟨11,8,4,23⟩,⟨8,5,2,14⟩,⟨5,3,2,11⟩,⟨2,3,1,8⟩⟩ :=
  splitC 0 1 2 3 1 leaf588 leaf589 (by decide +kernel)
theorem branch560 : Cone.Positive ⟨⟨23,8,4,2⟩,⟨14,5,2,1⟩,⟨11,3,2,1⟩,⟨8,3,1,1⟩⟩ :=
  splitC 2 3 1 2 1 leaf590 leaf591 (by decide +kernel)
theorem branch561 : Cone.Positive ⟨⟨11,8,4,2⟩,⟨8,5,2,1⟩,⟨5,3,2,1⟩,⟨2,3,1,1⟩⟩ :=
  splitC 0 3 1 6 1 branch559 branch560 (by decide +kernel)
theorem branch562 : Cone.Positive ⟨⟨11,4,4,2⟩,⟨8,3,2,1⟩,⟨5,1,2,1⟩,⟨2,1,1,1⟩⟩ :=
  splitC 1 3 1 2 1 branch558 branch561 (by decide +kernel)
theorem branch563 : Cone.Positive ⟨⟨11,4,2,2⟩,⟨8,3,1,1⟩,⟨5,1,1,1⟩,⟨2,1,0,1⟩⟩ :=
  splitC 2 3 1 1 1 branch556 branch562 (by decide +kernel)
theorem branch564 : Cone.Positive ⟨⟨5,4,2,2⟩,⟨5,3,1,1⟩,⟨2,1,1,1⟩,⟨2,1,0,1⟩⟩ :=
  splitC 0 2 1 3 1 branch555 branch563 (by decide +kernel)
theorem branch565 : Cone.Positive ⟨⟨5,1,2,2⟩,⟨5,1,1,1⟩,⟨2,0,1,1⟩,⟨2,0,0,1⟩⟩ :=
  splitC 1 3 2 1 1 branch546 branch564 (by decide +kernel)
theorem branch566 : Cone.Positive ⟨⟨1,1,2,2⟩,⟨1,1,1,1⟩,⟨1,0,1,1⟩,⟨1,0,0,1⟩⟩ :=
  splitC 0 1 2 3 1 branch540 branch565 (by decide +kernel)
#print axioms branch450
end MAIS.O4.Dense.Pack

