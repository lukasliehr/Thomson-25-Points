import T25.EightG3D
import T25.FaceOuter
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T25.C8.G3
open T25.Cls T25.Face T25.Face.K

theorem s4 : words (leaf T L4 B4 0 0 4) 67372036 4 0 0 0 = true := by decide +kernel
theorem s5 : words (leaf T L5 B5 0 0 5) 84215045 5 0 0 0 = true := by decide +kernel
theorem s6 : words (leaf T L6 B6 0 0 6) 101058054 6 0 0 0 = true := by decide +kernel
theorem l4 : labs T.d 1423257 0 14439703 B4 Q O 0 256 = true := by decide +kernel
theorem l5 : labs T.d 1423257 0 20311024 B5 Q O 1 256 = true := by decide +kernel
theorem l6 : labs T.d 1423257 0 26182498 B6 Q O 2 256 = true := by decide +kernel
theorem l7 : labs T.d 1423257 0 32054517 B7 Q O 3 256 = true := by decide +kernel
theorem p8 : pot T.M T.A P8 5977262 4 256 = true := by decide +kernel
theorem sy : symm T.M T.A 1280 = true := by decide +kernel
theorem co : loop1 T.A Q F (fun _ => true) = true := by decide +kernel
theorem ve : vecs T.X b O = true := by decide +kernel
theorem sS : chkS p (K.sum H) H rowS (vS b) = true := by decide +kernel
theorem sL : chkL p (K.sum H) H rowL (vL b) = true := by decide +kernel
theorem ou : outOK 276978483140055660679575521154310658598553426872826080593424264214176807023660163124123274254828011726923049202224793480793868237276543994954010579940377664898144237780470377568655909939538265926807969022980227546033961457550130800932105433260772020185747203501713259671584768 138489241570027830339787760577155329299276713436413040296712132107088403511830081562061637127414005863461524601112396740396934118638271997477005289970188832449072118890235188784327954969769132963403984511490113773016980728775065400466052716630386010092873601750856629835792384 p H [1097, 1165, 1233, 1505, 1776, 1912, 1980, 2014, 2048] [1097, 1165, 1233, 1505, 1776, 1912, 1980, 2014, 2048] [1014, 1040, 1067] [1021, 1035, 1042, 1050, 1080] = true := by decide +kernel
end T25.C8.G3
