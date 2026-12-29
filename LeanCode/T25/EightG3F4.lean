import T25.EightG3D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T25.C8.G3
open T25.Cls T25.Face T25.Face.K

theorem S36 : mkS T F36 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M36 : mkL T F36 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S37 : mkS T F37 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M37 : mkL T F37 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S38 : mkS T F38 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M38 : mkL T F38 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem PS3 : ∀ g ∈ G3.map (fS T), GoodS p 1423257 g := (goodS_add (goodS_of S36) (goodS_add (goodS_of S37) (goodS_of S38)))
theorem PL3 : ∀ g ∈ G3.flatMap (fL T), GoodL p 1423257 g := (goodL_add (goodL_of M36) (goodL_add (goodL_of M37) (goodL_of M38)))
end T25.C8.G3
