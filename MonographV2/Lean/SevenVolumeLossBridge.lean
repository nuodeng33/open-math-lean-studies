import SevenVolumeArithmetic
import SevenVolumeSum24
namespace ChapterSixVolume
attribute [local irreducible] List.range List.foldl
 theorem losses_as_fold (n:Nat) : losses n =
    812*24*288*U-(List.range 24).foldl (fun a m=>a+contribution n (m+1)) 0 := rfl
attribute [local irreducible] losses contribution
 theorem losses_as_sum24 (n:Nat) : losses n=812*24*288*U-sum24 (contribution n) :=
   (losses_as_fold n).trans (congrArg (fun v=>812*24*288*U-v) (fold24 (contribution n)))
#print axioms losses_as_sum24
end ChapterSixVolume
