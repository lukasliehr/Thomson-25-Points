import T25.EightG3D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T25.C8.G3
open T25.Cls T25.Face T25.Face.K

theorem s72 : words (leaf T L7 B7 0 0 7) 117901063 6 2 2 65536 = true := by decide +kernel
theorem s73 : words (leaf T L7 B7 0 0 7) 117901063 6 3 2 16777216 = true := by decide +kernel
end T25.C8.G3
