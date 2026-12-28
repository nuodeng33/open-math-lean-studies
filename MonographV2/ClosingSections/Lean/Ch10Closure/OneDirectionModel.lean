import Ch10Closure.PromotionFullRank
namespace Ch10Closure.OneDirection
open Polynomial Ch10Closure.PromotionFullRank
section
variable {R:Type*} [CommRing R]
def odX (i:Nat):List R:=listMonom i 1
def odSlice (z:List R) (lo len:Nat):List R:=(z.drop lo).take len
def odForm (cs:List R) (bs:List (List R)):List R:=
  (cs.zip bs).foldl (fun acc p=>listAdd acc (listScale p.1 p.2)) []
def odL (z:List R) (half:R):List R:=listAdd (listAdd (odX 4) (listScale (-half) (odX 2))) (listScale (z.getD 0 0) (odX 1))
def odH (z:List R):List R:=listAdd (odX 8) (odForm (odSlice z 1 6) ([6,5,4,3,2,1].map odX))
def odT (z:List R) (half:R):List R:=listMul (odH z) (odL z half)
def odU (z:List R):List (List R):=[odH z,odX 4,odX 2,odX 1]
def odV (z:List R) (half:R):List (List R):=odT z half::(odU z++[odX 0])
def odLow : List (List R):=[6,5,4,3,2,1,0].map odX
def odLeft (z:List R) (half:R):List R:=listAdd (odT z half) (odForm (odSlice z 7 4) (odU z))
def odRight (z:List R) (half:R):List R:=listAdd (odT z half) (odForm (odSlice z 11 4) (odU z))
def odA (z:List R) (half:R):List R:=listMul (odLeft z half) (odRight z half)
def odC (z:List R):List R:=odForm (odSlice z 16 7) odLow
def odG (z:List R) (half:R):List R:=
  listAdd (listAdd (listMul (listMul (odH z) (odH z)) (listAdd (odL z half) [z.getD 15 0])) (listMul (odH z) (odC z))) (odForm (odSlice z 23 7) odLow)
def odF (z:List R) (half:R):List R:=listAdd (listAdd (odA z half) (listScale (z.getD 30 0) (odG z half))) (odForm (odSlice z 31 6) (odV z half))
def odY (z:List R) (half:R):List R:=listAdd (listMul (odF z half) (odG z half)) (odForm (odSlice z 37 6) (odV z half))
 theorem odForm_fold_poly (cs:List R) (bs:List (List R)) (acc:List R) :
    toPoly ((cs.zip bs).foldl (fun a p=>listAdd a (listScale p.1 p.2)) acc)=
    (cs.zip bs).foldl (fun a p=>a+C p.1*toPoly p.2) (toPoly acc) := by
  induction cs generalizing bs acc with
  | nil=>rfl
  | cons c cs ih=>
    cases bs with
    | nil=>rfl
    | cons b bs=>
      simp only [List.zip_cons_cons,List.foldl_cons,ih,toPoly_listAdd,toPoly_listScale]
 theorem odForm_poly (cs:List R) (bs:List (List R)) :
    toPoly (odForm cs bs)=(cs.zip bs).foldl (fun a p=>a+C p.1*toPoly p.2) 0 := odForm_fold_poly cs bs []
 theorem odY_poly (z:List R) (half:R) : toPoly (odY z half)=
    toPoly (odF z half)*toPoly (odG z half)+ (odSlice z 37 6 |>.zip (odV z half)).foldl (fun a p=>a+C p.1*toPoly p.2) 0 := by
  rw [odY,toPoly_listAdd,toPoly_listMul,odForm_poly]
end
end Ch10Closure.OneDirection
