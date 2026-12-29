import T25.EightG3D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T25.C8.G3
open T25.Cls T25.Face T25.Face.K

theorem S12 : mkS T F12 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M12 : mkL T F12 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S13 : mkS T F13 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M13 : mkL T F13 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S14 : mkS T F14 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M14 : mkL T F14 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S15 : mkS T F15 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M15 : mkL T F15 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S16 : mkS T F16 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M16 : mkL T F16 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S17 : mkS T F17 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M17 : mkL T F17 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S18 : mkS T F18 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M18 : mkL T F18 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S19 : mkS T F19 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M19 : mkL T F19 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S20 : mkS T F20 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M20 : mkL T F20 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S21 : mkS T F21 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M21 : mkL T F21 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S22 : mkS T F22 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M22 : mkL T F22 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S23 : mkS T F23 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M23 : mkL T F23 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem PS1 : ∀ g ∈ G1.map (fS T), GoodS p 1423257 g := (goodS_add (goodS_of S12) (goodS_add (goodS_of S13) (goodS_add (goodS_of S14) (goodS_add (goodS_of S15) (goodS_add (goodS_of S16) (goodS_add (goodS_of S17) (goodS_add (goodS_of S18) (goodS_add (goodS_of S19) (goodS_add (goodS_of S20) (goodS_add (goodS_of S21) (goodS_add (goodS_of S22) (goodS_of S23))))))))))))
theorem PL1 : ∀ g ∈ G1.flatMap (fL T), GoodL p 1423257 g := (goodL_add (goodL_of M12) (goodL_add (goodL_of M13) (goodL_add (goodL_of M14) (goodL_add (goodL_of M15) (goodL_add (goodL_of M16) (goodL_add (goodL_of M17) (goodL_add (goodL_of M18) (goodL_add (goodL_of M19) (goodL_add (goodL_of M20) (goodL_add (goodL_of M21) (goodL_add (goodL_of M22) (goodL_of M23))))))))))))
end T25.C8.G3
