import T25.EightG3D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T25.C8.G3
open T25.Cls T25.Face T25.Face.K

theorem S0 : mkS T F0 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M0 : mkL T F0 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S1 : mkS T F1 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M1 : mkL T F1 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S2 : mkS T F2 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M2 : mkL T F2 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S3 : mkS T F3 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M3 : mkL T F3 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S4 : mkS T F4 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M4 : mkL T F4 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S5 : mkS T F5 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M5 : mkL T F5 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S6 : mkS T F6 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M6 : mkL T F6 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S7 : mkS T F7 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M7 : mkL T F7 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S8 : mkS T F8 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M8 : mkL T F8 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S9 : mkS T F9 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M9 : mkL T F9 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S10 : mkS T F10 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M10 : mkL T F10 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S11 : mkS T F11 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M11 : mkL T F11 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem PS0 : ∀ g ∈ G0.map (fS T), GoodS p 1423257 g := (goodS_add (goodS_of S0) (goodS_add (goodS_of S1) (goodS_add (goodS_of S2) (goodS_add (goodS_of S3) (goodS_add (goodS_of S4) (goodS_add (goodS_of S5) (goodS_add (goodS_of S6) (goodS_add (goodS_of S7) (goodS_add (goodS_of S8) (goodS_add (goodS_of S9) (goodS_add (goodS_of S10) (goodS_of S11))))))))))))
theorem PL0 : ∀ g ∈ G0.flatMap (fL T), GoodL p 1423257 g := (goodL_add (goodL_of M0) (goodL_add (goodL_of M1) (goodL_add (goodL_of M2) (goodL_add (goodL_of M3) (goodL_add (goodL_of M4) (goodL_add (goodL_of M5) (goodL_add (goodL_of M6) (goodL_add (goodL_of M7) (goodL_add (goodL_of M8) (goodL_add (goodL_of M9) (goodL_add (goodL_of M10) (goodL_of M11))))))))))))
end T25.C8.G3
