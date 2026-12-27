import JetWords.Slim.Passage
import JetWords.Slim.V06.Data

namespace JetWords.CaseV06
def m : Layout := Slim.V06.m
def d : Test := Slim.V06.d.lift
def xs : Array Input := Slim.V06.xs.map Slim.Input.lift

theorem from_checked
    (ok : Slim.accepts Slim.V06.m Slim.V06.xs Slim.sevenCubeOps Slim.sevenCubeEnds Slim.V06.d = true) :
    accepts m xs ChapterSixVolume.sevenCubeOps ChapterSixVolume.sevenCubeEnds d = true :=
  Slim.cube_transfer ok

#print axioms from_checked
end JetWords.CaseV06
