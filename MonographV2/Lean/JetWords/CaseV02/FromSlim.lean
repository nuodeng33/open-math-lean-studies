import JetWords.Slim.Passage
import JetWords.Slim.V02.Data

namespace JetWords.CaseV02
def m : Layout := Slim.V02.m
def d : Test := Slim.V02.d.lift
def xs : Array Input := Slim.V02.xs.map Slim.Input.lift

theorem from_checked
    (ok : Slim.accepts Slim.V02.m Slim.V02.xs Slim.sevenCubeOps Slim.sevenCubeEnds Slim.V02.d = true) :
    accepts m xs ChapterSixVolume.sevenCubeOps ChapterSixVolume.sevenCubeEnds d = true :=
  Slim.cube_transfer ok

#print axioms from_checked
end JetWords.CaseV02
