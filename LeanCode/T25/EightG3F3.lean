import T25.EightG3D
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
namespace T25.C8.G3
open T25.Cls T25.Face T25.Face.K

theorem S24 : mkS T F24 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M24 : mkL T F24 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S25 : mkS T F25 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M25 : mkL T F25 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S26 : mkS T F26 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M26 : mkL T F26 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S27 : mkS T F27 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M27 : mkL T F27 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S28 : mkS T F28 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M28 : mkL T F28 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S29 : mkS T F29 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M29 : mkL T F29 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S30 : mkS T F30 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M30 : mkL T F30 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S31 : mkS T F31 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M31 : mkL T F31 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S32 : mkS T F32 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M32 : mkL T F32 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S33 : mkS T F33 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M33 : mkL T F33 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S34 : mkS T F34 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M34 : mkL T F34 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem S35 : mkS T F35 (fun l => allS p 1423257 rawS cfS c40 mX bX top40 l) = true := by decide +kernel
theorem M35 : mkL T F35 (fun l => allL' p 1423257 rawL cfL c40 c21 mX bX W0 rp61 top61 l) = true := by decide +kernel
theorem PS2 : ∀ g ∈ G2.map (fS T), GoodS p 1423257 g := (goodS_add (goodS_of S24) (goodS_add (goodS_of S25) (goodS_add (goodS_of S26) (goodS_add (goodS_of S27) (goodS_add (goodS_of S28) (goodS_add (goodS_of S29) (goodS_add (goodS_of S30) (goodS_add (goodS_of S31) (goodS_add (goodS_of S32) (goodS_add (goodS_of S33) (goodS_add (goodS_of S34) (goodS_of S35))))))))))))
theorem PL2 : ∀ g ∈ G2.flatMap (fL T), GoodL p 1423257 g := (goodL_add (goodL_of M24) (goodL_add (goodL_of M25) (goodL_add (goodL_of M26) (goodL_add (goodL_of M27) (goodL_add (goodL_of M28) (goodL_add (goodL_of M29) (goodL_add (goodL_of M30) (goodL_add (goodL_of M31) (goodL_add (goodL_of M32) (goodL_add (goodL_of M33) (goodL_add (goodL_of M34) (goodL_of M35))))))))))))
end T25.C8.G3
