import T25.Main45
import T25.Balls45
import T25.ClC00
import T25.ClC01
import T25.ClC02
import T25.ClC03
import T25.ClC04
import T25.ClC05
import T25.ClC10
import T25.ClC11
import T25.ClC12
import T25.LnCv13F
import T25.LnCv14F
import T25.LnCv15
import T25.ClC16
import T25.ClC20
import T25.ClC21
import T25.LnCv22F
import T25.LnCv23F
import T25.LnCv24F
import T25.LnCv25
import T25.ClC26
import T25.ClC30
import T25.ClC31
import T25.LnCv32F
import T25.LnCv33F
import T25.LnCv34F
import T25.LnCv35F
import T25.LnCv36
import T25.ClC40
import T25.ClC41
import T25.LnCv42F
import T25.LnCv43F
import T25.LnCv44F
import T25.LnCv45F
import T25.LnCv46
import T25.ClC50
import T25.ClC51
import T25.LnCv52F
import T25.LnCv53F
import T25.LnCv54F
import T25.LnCv55F
import T25.LnCv56
import T25.ClC60
import T25.LnC61
import T25.ClC62
import T25.LnCv63F
import T25.LnCv64F
import T25.LnCv65F
import T25.LnCv66
import T25.ClC72
import T25.ClC73
import T25.LnC74
import T25.LnCv75
import T25.ClE001
import T25.ClE011
import T25.ClE021
import T25.LnEL031
import T25.ClE101
import T25.ClE111
import T25.ClE121
import T25.ClE131
import T25.ClE201
import T25.LnE211F
import T25.LnE221F
import T25.LnE231
import T25.ClE301
import T25.LnE311F
import T25.LnE321F
import T25.LnE331
import T25.LnE341
import T25.ClE401
import T25.LnE411F
import T25.LnE421F
import T25.LnE431
import T25.LnE441
import T25.ClE501
import T25.LnE511F
import T25.LnE521F
import T25.LnE531F
import T25.ClE601
import T25.ClE611
import T25.LnE621F
import T25.LnE631F
import T25.LnE701
import T25.NearOutN1
import T25.NearV12
import T25.NearV16
import T25.NearV26
import T25.NearV36
import T25.NearV136
import T25.NearOutN2
import T25.NearV70
import T25.NearV89
import T25.NearV44
import T25.NearV55
import T25.NearV56
import T25.NearV46
import T25.NearV109
import T25.NearV104
import T25.NearV239
import T25.NearV115
import T25.NearV86
import T25.NearV72
import T25.NearV77
import T25.NearV112
import T25.NearV45
import T25.NearV43
import T25.NearV58
import T25.NearV92
import T25.NearV63
import T25.NearV83
import T25.NearV91
import T25.NearV93
import T25.NearV214
import T25.NearV209
import T25.NearV71
import T25.NearV47
import T25.NearV29
import T25.NearV53
import T25.NearV32
import T25.NearV31
import T25.NearV52
import T25.NearV116
import T25.NearV228
import T25.NearV144
import T25.NearV54
import T25.NearV76
import T25.NearV78
import T25.NearV145
import T25.NearV102
import T25.NearV88
import T25.NearV22
import T25.NearV4
import T25.NearV80
import T25.NearV41
import T25.NearV66
import T25.NearV39
import T25.NearV57
import T25.NearV24
import T25.NearV221
import T25.NearV67
import T25.NearV48
import T25.NearV220
import T25.NearV37
import T25.NearV61
import T25.NearV90
import T25.NearV17
import T25.NearV84
import T25.NearV79
import T25.NearV51
import T25.NearV65
import T25.NearV23
import T25.NearV75
import T25.NearV42
import T25.NearV60
import T25.NearV123
import T25.NearV28
import T25.NearV129
import T25.NearV38
import T25.NearV33
import T25.NearV30
import T25.NearV27
import T25.NearV148
import T25.NearV35
import T25.NearV69
import T25.NearV9
import T25.NearV180
import T25.NearV68
import T25.NearV147
import T25.NearV50
import T25.NearV59
import T25.NearV49
import T25.NearV15
import T25.NearV25
import T25.NearV74
import T25.NearV105
import T25.NearV120
import T25.NearV167
import T25.NearV171
import T25.NearV5
import T25.NearV226
import T25.NearV62
import T25.NearV34
import T25.NearV20
import T25.NearV73
import T25.NearV162
import T25.NearV223
import T25.NearV227
import T25.NearV237
import T25.NearV64
import T25.NearV21
import T25.NearV3
import T25.NearV94
import T25.NearV85
import T25.NearV14
import T25.NearV18
import T25.NearV6
import T25.NearV1
import T25.NearV82
import T25.NearV11
import T25.NearV40
import T25.NearV13
import T25.NearV19
import T25.NearV8
import T25.NearV10
import T25.NearV7
import T25.NearV2
import T25.NearV0
/-! # The end of the proof

All certificates are put together. `T25.Balls45.main` proves the theorem from three statements: every class of hulls without a
vertex of degree 8 is closed (`S7`, 52 classes), every class with one such vertex is excluded (`S8`, 31 classes), and every hull of
the list `FL25` (248 hulls) admits only minimizers in the balls around the four known critical points. Each statement below is the theorem of
one module; `T25.thomson25` is the main theorem, without hypotheses. -/
namespace T25.Fin
open T25 T25.Gen T25.Tab

/-- the classes `(n4, n7)` without a vertex of degree 8 -/
def D7 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (7, 2), (7, 3), (7, 4), (7, 5)]
theorem sevenD : ∀ p ∈ D7, Done FL25 fun x y => x = p.1 ∧ y = p.2 :=
  List.forall_mem_cons.2 ⟨T25.Cl.C00.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C01.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C02.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C03.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C04.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C05.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C10.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C11.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C12.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv13.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv14.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv15.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C16.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C20.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C21.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv22.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv23.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv24.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv25.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C26.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C30.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C31.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv32.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv33.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv34.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv35.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv36.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C40.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C41.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv42.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv43.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv44.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv45.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv46.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C50.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C51.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv52.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv53.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv54.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv55.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv56.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C60.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.C61.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C62.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv63.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv64.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv65.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv66.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C72.done known,
  List.forall_mem_cons.2 ⟨T25.Cl.C73.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.C74.done known,
  List.forall_mem_cons.2 ⟨T25.Ln.Cv75.done known,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

/-- the classes `(n4, n7)` with one vertex of degree 8 -/
def D8 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2), (5, 3), (6, 0), (6, 1), (6, 2), (6, 3), (7, 0)]
theorem eightD : ∀ p ∈ D8, C8.Shut8 fun x y z => z = 1 ∧ (x, y) = p :=
  List.forall_mem_cons.2 ⟨T25.Cl.E001.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E011.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E021.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.EL031.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E101.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E111.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E121.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E131.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E201.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E211.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E221.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E231.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E301.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E311.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E321.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E331.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E341.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E401.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E411.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E421.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E431.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E441.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E501.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E511.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E521.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E531.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E601.shut known,
  List.forall_mem_cons.2 ⟨T25.Cl.E611.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E621.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E631.shut known,
  List.forall_mem_cons.2 ⟨T25.Ln.E701.shut known,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem one12 : ∀ k ∈ [12], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 12 0 = T25.Near.NearH12.r := by decide +kernel
  rw [e]; exact T25.Near.NearV12.valley List45.TT known

theorem one16 : ∀ k ∈ [16], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 16 0 = T25.Near.NearH16.r := by decide +kernel
  rw [e]; exact T25.Near.NearV16.valley List45.TT known

theorem one26 : ∀ k ∈ [26], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 26 0 = T25.Near.NearH26.r := by decide +kernel
  rw [e]; exact T25.Near.NearV26.valley List45.TT known

theorem one36 : ∀ k ∈ [36], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 36 0 = T25.Near.NearH36.r := by decide +kernel
  rw [e]; exact T25.Near.NearV36.valley List45.TT known

theorem one136 : ∀ k ∈ [136], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 136 0 = T25.Near.NearH136.r := by decide +kernel
  rw [e]; exact T25.Near.NearV136.valley List45.TT known

theorem one70 : ∀ k ∈ [70], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 70 0 = T25.Near.NearH70.r := by decide +kernel
  rw [e]; exact T25.Near.NearV70.valley List45.TT known

theorem one89 : ∀ k ∈ [89], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 89 0 = T25.Near.NearH89.r := by decide +kernel
  rw [e]; exact T25.Near.NearV89.valley List45.TT known

theorem one44 : ∀ k ∈ [44], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 44 0 = T25.Near.NearH44.r := by decide +kernel
  rw [e]; exact T25.Near.NearV44.valley List45.TT known

theorem one55 : ∀ k ∈ [55], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 55 0 = T25.Near.NearH55.r := by decide +kernel
  rw [e]; exact T25.Near.NearV55.valley List45.TT known

theorem one56 : ∀ k ∈ [56], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 56 0 = T25.Near.NearH56.r := by decide +kernel
  rw [e]; exact T25.Near.NearV56.valley List45.TT known

theorem one46 : ∀ k ∈ [46], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 46 0 = T25.Near.NearH46.r := by decide +kernel
  rw [e]; exact T25.Near.NearV46.valley List45.TT known

theorem one109 : ∀ k ∈ [109], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 109 0 = T25.Near.NearH109.r := by decide +kernel
  rw [e]; exact T25.Near.NearV109.valley List45.TT known

theorem one104 : ∀ k ∈ [104], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 104 0 = T25.Near.NearH104.r := by decide +kernel
  rw [e]; exact T25.Near.NearV104.valley List45.TT known

theorem one239 : ∀ k ∈ [239], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 239 0 = T25.Near.NearH239.r := by decide +kernel
  rw [e]; exact T25.Near.NearV239.valley List45.TT known

theorem one115 : ∀ k ∈ [115], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 115 0 = T25.Near.NearH115.r := by decide +kernel
  rw [e]; exact T25.Near.NearV115.valley List45.TT known

theorem one86 : ∀ k ∈ [86], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 86 0 = T25.Near.NearH86.r := by decide +kernel
  rw [e]; exact T25.Near.NearV86.valley List45.TT known

theorem one72 : ∀ k ∈ [72], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 72 0 = T25.Near.NearH72.r := by decide +kernel
  rw [e]; exact T25.Near.NearV72.valley List45.TT known

theorem one77 : ∀ k ∈ [77], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 77 0 = T25.Near.NearH77.r := by decide +kernel
  rw [e]; exact T25.Near.NearV77.valley List45.TT known

theorem one112 : ∀ k ∈ [112], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 112 0 = T25.Near.NearH112.r := by decide +kernel
  rw [e]; exact T25.Near.NearV112.valley List45.TT known

theorem one45 : ∀ k ∈ [45], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 45 0 = T25.Near.NearH45.r := by decide +kernel
  rw [e]; exact T25.Near.NearV45.valley List45.TT known

theorem one43 : ∀ k ∈ [43], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 43 0 = T25.Near.NearH43.r := by decide +kernel
  rw [e]; exact T25.Near.NearV43.valley List45.TT known

theorem one58 : ∀ k ∈ [58], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 58 0 = T25.Near.NearH58.r := by decide +kernel
  rw [e]; exact T25.Near.NearV58.valley List45.TT known

theorem one92 : ∀ k ∈ [92], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 92 0 = T25.Near.NearH92.r := by decide +kernel
  rw [e]; exact T25.Near.NearV92.valley List45.TT known

theorem one63 : ∀ k ∈ [63], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 63 0 = T25.Near.NearH63.r := by decide +kernel
  rw [e]; exact T25.Near.NearV63.valley List45.TT known

theorem one83 : ∀ k ∈ [83], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 83 0 = T25.Near.NearH83.r := by decide +kernel
  rw [e]; exact T25.Near.NearV83.valley List45.TT known

theorem one91 : ∀ k ∈ [91], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 91 0 = T25.Near.NearH91.r := by decide +kernel
  rw [e]; exact T25.Near.NearV91.valley List45.TT known

theorem one93 : ∀ k ∈ [93], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 93 0 = T25.Near.NearH93.r := by decide +kernel
  rw [e]; exact T25.Near.NearV93.valley List45.TT known

theorem one214 : ∀ k ∈ [214], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 214 0 = T25.Near.NearH214.r := by decide +kernel
  rw [e]; exact T25.Near.NearV214.valley List45.TT known

theorem one209 : ∀ k ∈ [209], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 209 0 = T25.Near.NearH209.r := by decide +kernel
  rw [e]; exact T25.Near.NearV209.valley List45.TT known

theorem one71 : ∀ k ∈ [71], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 71 0 = T25.Near.NearH71.r := by decide +kernel
  rw [e]; exact T25.Near.NearV71.valley List45.TT known

theorem one47 : ∀ k ∈ [47], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 47 0 = T25.Near.NearH47.r := by decide +kernel
  rw [e]; exact T25.Near.NearV47.valley List45.TT known

theorem one29 : ∀ k ∈ [29], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 29 0 = T25.Near.NearH29.r := by decide +kernel
  rw [e]; exact T25.Near.NearV29.valley List45.TT known

theorem one53 : ∀ k ∈ [53], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 53 0 = T25.Near.NearH53.r := by decide +kernel
  rw [e]; exact T25.Near.NearV53.valley List45.TT known

theorem one32 : ∀ k ∈ [32], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 32 0 = T25.Near.NearH32.r := by decide +kernel
  rw [e]; exact T25.Near.NearV32.valley List45.TT known

theorem one31 : ∀ k ∈ [31], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 31 0 = T25.Near.NearH31.r := by decide +kernel
  rw [e]; exact T25.Near.NearV31.valley List45.TT known

theorem one52 : ∀ k ∈ [52], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 52 0 = T25.Near.NearH52.r := by decide +kernel
  rw [e]; exact T25.Near.NearV52.valley List45.TT known

theorem one116 : ∀ k ∈ [116], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 116 0 = T25.Near.NearH116.r := by decide +kernel
  rw [e]; exact T25.Near.NearV116.valley List45.TT known

theorem one228 : ∀ k ∈ [228], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 228 0 = T25.Near.NearH228.r := by decide +kernel
  rw [e]; exact T25.Near.NearV228.valley List45.TT known

theorem one144 : ∀ k ∈ [144], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 144 0 = T25.Near.NearH144.r := by decide +kernel
  rw [e]; exact T25.Near.NearV144.valley List45.TT known

theorem one54 : ∀ k ∈ [54], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 54 0 = T25.Near.NearH54.r := by decide +kernel
  rw [e]; exact T25.Near.NearV54.valley List45.TT known

theorem one76 : ∀ k ∈ [76], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 76 0 = T25.Near.NearH76.r := by decide +kernel
  rw [e]; exact T25.Near.NearV76.valley List45.TT known

theorem one78 : ∀ k ∈ [78], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 78 0 = T25.Near.NearH78.r := by decide +kernel
  rw [e]; exact T25.Near.NearV78.valley List45.TT known

theorem one145 : ∀ k ∈ [145], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 145 0 = T25.Near.NearH145.r := by decide +kernel
  rw [e]; exact T25.Near.NearV145.valley List45.TT known

theorem one102 : ∀ k ∈ [102], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 102 0 = T25.Near.NearH102.r := by decide +kernel
  rw [e]; exact T25.Near.NearV102.valley List45.TT known

theorem one88 : ∀ k ∈ [88], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 88 0 = T25.Near.NearH88.r := by decide +kernel
  rw [e]; exact T25.Near.NearV88.valley List45.TT known

theorem one22 : ∀ k ∈ [22], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 22 0 = T25.Near.NearH22.r := by decide +kernel
  rw [e]; exact T25.Near.NearV22.valley List45.TT known

theorem one4 : ∀ k ∈ [4], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 4 0 = T25.Near.NearH4.r := by decide +kernel
  rw [e]; exact T25.Near.NearV4.valley known

theorem one80 : ∀ k ∈ [80], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 80 0 = T25.Near.NearH80.r := by decide +kernel
  rw [e]; exact T25.Near.NearV80.valley List45.TT known

theorem one41 : ∀ k ∈ [41], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 41 0 = T25.Near.NearH41.r := by decide +kernel
  rw [e]; exact T25.Near.NearV41.valley List45.TT known

theorem one66 : ∀ k ∈ [66], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 66 0 = T25.Near.NearH66.r := by decide +kernel
  rw [e]; exact T25.Near.NearV66.valley List45.TT known

theorem one39 : ∀ k ∈ [39], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 39 0 = T25.Near.NearH39.r := by decide +kernel
  rw [e]; exact T25.Near.NearV39.valley List45.TT known

theorem one57 : ∀ k ∈ [57], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 57 0 = T25.Near.NearH57.r := by decide +kernel
  rw [e]; exact T25.Near.NearV57.valley List45.TT known

theorem one24 : ∀ k ∈ [24], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 24 0 = T25.Near.NearH24.r := by decide +kernel
  rw [e]; exact T25.Near.NearV24.valley List45.TT known

theorem one221 : ∀ k ∈ [221], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 221 0 = T25.Near.NearH221.r := by decide +kernel
  rw [e]; exact T25.Near.NearV221.valley List45.TT known

theorem one67 : ∀ k ∈ [67], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 67 0 = T25.Near.NearH67.r := by decide +kernel
  rw [e]; exact T25.Near.NearV67.valley List45.TT known

theorem one48 : ∀ k ∈ [48], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 48 0 = T25.Near.NearH48.r := by decide +kernel
  rw [e]; exact T25.Near.NearV48.valley List45.TT known

theorem one220 : ∀ k ∈ [220], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 220 0 = T25.Near.NearH220.r := by decide +kernel
  rw [e]; exact T25.Near.NearV220.valley List45.TT known

theorem one37 : ∀ k ∈ [37], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 37 0 = T25.Near.NearH37.r := by decide +kernel
  rw [e]; exact T25.Near.NearV37.valley List45.TT known

theorem one61 : ∀ k ∈ [61], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 61 0 = T25.Near.NearH61.r := by decide +kernel
  rw [e]; exact T25.Near.NearV61.valley List45.TT known

theorem one90 : ∀ k ∈ [90], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 90 0 = T25.Near.NearH90.r := by decide +kernel
  rw [e]; exact T25.Near.NearV90.valley List45.TT known

theorem one17 : ∀ k ∈ [17], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 17 0 = T25.Near.NearH17.r := by decide +kernel
  rw [e]; exact T25.Near.NearV17.valley List45.TT known

theorem one84 : ∀ k ∈ [84], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 84 0 = T25.Near.NearH84.r := by decide +kernel
  rw [e]; exact T25.Near.NearV84.valley List45.TT known

theorem one79 : ∀ k ∈ [79], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 79 0 = T25.Near.NearH79.r := by decide +kernel
  rw [e]; exact T25.Near.NearV79.valley List45.TT known

theorem one51 : ∀ k ∈ [51], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 51 0 = T25.Near.NearH51.r := by decide +kernel
  rw [e]; exact T25.Near.NearV51.valley List45.TT known

theorem one65 : ∀ k ∈ [65], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 65 0 = T25.Near.NearH65.r := by decide +kernel
  rw [e]; exact T25.Near.NearV65.valley List45.TT known

theorem one23 : ∀ k ∈ [23], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 23 0 = T25.Near.NearH23.r := by decide +kernel
  rw [e]; exact T25.Near.NearV23.valley List45.TT known

theorem one75 : ∀ k ∈ [75], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 75 0 = T25.Near.NearH75.r := by decide +kernel
  rw [e]; exact T25.Near.NearV75.valley List45.TT known

theorem one42 : ∀ k ∈ [42], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 42 0 = T25.Near.NearH42.r := by decide +kernel
  rw [e]; exact T25.Near.NearV42.valley List45.TT known

theorem one60 : ∀ k ∈ [60], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 60 0 = T25.Near.NearH60.r := by decide +kernel
  rw [e]; exact T25.Near.NearV60.valley List45.TT known

theorem one123 : ∀ k ∈ [123], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 123 0 = T25.Near.NearH123.r := by decide +kernel
  rw [e]; exact T25.Near.NearV123.valley List45.TT known

theorem one28 : ∀ k ∈ [28], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 28 0 = T25.Near.NearH28.r := by decide +kernel
  rw [e]; exact T25.Near.NearV28.valley List45.TT known

theorem one129 : ∀ k ∈ [129], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 129 0 = T25.Near.NearH129.r := by decide +kernel
  rw [e]; exact T25.Near.NearV129.valley List45.TT known

theorem one38 : ∀ k ∈ [38], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 38 0 = T25.Near.NearH38.r := by decide +kernel
  rw [e]; exact T25.Near.NearV38.valley List45.TT known

theorem one33 : ∀ k ∈ [33], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 33 0 = T25.Near.NearH33.r := by decide +kernel
  rw [e]; exact T25.Near.NearV33.valley List45.TT known

theorem one30 : ∀ k ∈ [30], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 30 0 = T25.Near.NearH30.r := by decide +kernel
  rw [e]; exact T25.Near.NearV30.valley List45.TT known

theorem one27 : ∀ k ∈ [27], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 27 0 = T25.Near.NearH27.r := by decide +kernel
  rw [e]; exact T25.Near.NearV27.valley List45.TT known

theorem one148 : ∀ k ∈ [148], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 148 0 = T25.Near.NearH148.r := by decide +kernel
  rw [e]; exact T25.Near.NearV148.valley List45.TT known

theorem one35 : ∀ k ∈ [35], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 35 0 = T25.Near.NearH35.r := by decide +kernel
  rw [e]; exact T25.Near.NearV35.valley List45.TT known

theorem one69 : ∀ k ∈ [69], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 69 0 = T25.Near.NearH69.r := by decide +kernel
  rw [e]; exact T25.Near.NearV69.valley List45.TT known

theorem one9 : ∀ k ∈ [9], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 9 0 = T25.Near.NearH9.r := by decide +kernel
  rw [e]; exact T25.Near.NearV9.valley List45.TT known

theorem one180 : ∀ k ∈ [180], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 180 0 = T25.Near.NearH180.r := by decide +kernel
  rw [e]; exact T25.Near.NearV180.valley List45.TT known

theorem one68 : ∀ k ∈ [68], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 68 0 = T25.Near.NearH68.r := by decide +kernel
  rw [e]; exact T25.Near.NearV68.valley List45.TT known

theorem one147 : ∀ k ∈ [147], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 147 0 = T25.Near.NearH147.r := by decide +kernel
  rw [e]; exact T25.Near.NearV147.valley List45.TT known

theorem one50 : ∀ k ∈ [50], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 50 0 = T25.Near.NearH50.r := by decide +kernel
  rw [e]; exact T25.Near.NearV50.valley List45.TT known

theorem one59 : ∀ k ∈ [59], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 59 0 = T25.Near.NearH59.r := by decide +kernel
  rw [e]; exact T25.Near.NearV59.valley List45.TT known

theorem one49 : ∀ k ∈ [49], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 49 0 = T25.Near.NearH49.r := by decide +kernel
  rw [e]; exact T25.Near.NearV49.valley List45.TT known

theorem one15 : ∀ k ∈ [15], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 15 0 = T25.Near.NearH15.r := by decide +kernel
  rw [e]; exact T25.Near.NearV15.valley List45.TT known

theorem one25 : ∀ k ∈ [25], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 25 0 = T25.Near.NearH25.r := by decide +kernel
  rw [e]; exact T25.Near.NearV25.valley List45.TT known

theorem one74 : ∀ k ∈ [74], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 74 0 = T25.Near.NearH74.r := by decide +kernel
  rw [e]; exact T25.Near.NearV74.valley List45.TT known

theorem one105 : ∀ k ∈ [105], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 105 0 = T25.Near.NearH105.r := by decide +kernel
  rw [e]; exact T25.Near.NearV105.valley List45.TT known

theorem one120 : ∀ k ∈ [120], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 120 0 = T25.Near.NearH120.r := by decide +kernel
  rw [e]; exact T25.Near.NearV120.valley List45.TT known

theorem one167 : ∀ k ∈ [167], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 167 0 = T25.Near.NearH167.r := by decide +kernel
  rw [e]; exact T25.Near.NearV167.valley List45.TT known

theorem one171 : ∀ k ∈ [171], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 171 0 = T25.Near.NearH171.r := by decide +kernel
  rw [e]; exact T25.Near.NearV171.valley List45.TT known

theorem one5 : ∀ k ∈ [5], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 5 0 = T25.Near.NearH5.r := by decide +kernel
  rw [e]; exact T25.Near.NearV5.valley known

theorem one226 : ∀ k ∈ [226], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 226 0 = T25.Near.NearH226.r := by decide +kernel
  rw [e]; exact T25.Near.NearV226.valley List45.TT known

theorem one62 : ∀ k ∈ [62], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 62 0 = T25.Near.NearH62.r := by decide +kernel
  rw [e]; exact T25.Near.NearV62.valley List45.TT known

theorem one34 : ∀ k ∈ [34], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 34 0 = T25.Near.NearH34.r := by decide +kernel
  rw [e]; exact T25.Near.NearV34.valley List45.TT known

theorem one20 : ∀ k ∈ [20], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 20 0 = T25.Near.NearH20.r := by decide +kernel
  rw [e]; exact T25.Near.NearV20.valley List45.TT known

theorem one73 : ∀ k ∈ [73], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 73 0 = T25.Near.NearH73.r := by decide +kernel
  rw [e]; exact T25.Near.NearV73.valley List45.TT known

theorem one162 : ∀ k ∈ [162], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 162 0 = T25.Near.NearH162.r := by decide +kernel
  rw [e]; exact T25.Near.NearV162.valley List45.TT known

theorem one223 : ∀ k ∈ [223], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 223 0 = T25.Near.NearH223.r := by decide +kernel
  rw [e]; exact T25.Near.NearV223.valley List45.TT known

theorem one227 : ∀ k ∈ [227], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 227 0 = T25.Near.NearH227.r := by decide +kernel
  rw [e]; exact T25.Near.NearV227.valley List45.TT known

theorem one237 : ∀ k ∈ [237], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 237 0 = T25.Near.NearH237.r := by decide +kernel
  rw [e]; exact T25.Near.NearV237.valley List45.TT known

theorem one64 : ∀ k ∈ [64], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 64 0 = T25.Near.NearH64.r := by decide +kernel
  rw [e]; exact T25.Near.NearV64.valley List45.TT known

theorem one21 : ∀ k ∈ [21], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 21 0 = T25.Near.NearH21.r := by decide +kernel
  rw [e]; exact T25.Near.NearV21.valley List45.TT known

theorem one3 : ∀ k ∈ [3], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 3 0 = T25.Near.NearH3.r := by decide +kernel
  rw [e]; exact T25.Near.NearV3.valley known

theorem one94 : ∀ k ∈ [94], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 94 0 = T25.Near.NearH94.r := by decide +kernel
  rw [e]; exact T25.Near.NearV94.valley List45.TT known

theorem one85 : ∀ k ∈ [85], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 85 0 = T25.Near.NearH85.r := by decide +kernel
  rw [e]; exact T25.Near.NearV85.valley List45.TT known

theorem one14 : ∀ k ∈ [14], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 14 0 = T25.Near.NearH14.r := by decide +kernel
  rw [e]; exact T25.Near.NearV14.valley List45.TT known

theorem one18 : ∀ k ∈ [18], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 18 0 = T25.Near.NearH18.r := by decide +kernel
  rw [e]; exact T25.Near.NearV18.valley List45.TT known

theorem one6 : ∀ k ∈ [6], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 6 0 = T25.Near.NearH6.r := by decide +kernel
  rw [e]; exact T25.Near.NearV6.valley known

theorem one1 : ∀ k ∈ [1], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 1 0 = T25.Near.NearH1.r := by decide +kernel
  rw [e]; exact T25.Near.NearV1.valley known

theorem one82 : ∀ k ∈ [82], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 82 0 = T25.Near.NearH82.r := by decide +kernel
  rw [e]; exact T25.Near.NearV82.valley List45.TT known

theorem one11 : ∀ k ∈ [11], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 11 0 = T25.Near.NearH11.r := by decide +kernel
  rw [e]; exact T25.Near.NearV11.valley List45.TT known

theorem one40 : ∀ k ∈ [40], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 40 0 = T25.Near.NearH40.r := by decide +kernel
  rw [e]; exact T25.Near.NearV40.valley List45.TT known

theorem one13 : ∀ k ∈ [13], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 13 0 = T25.Near.NearH13.r := by decide +kernel
  rw [e]; exact T25.Near.NearV13.valley List45.TT known

theorem one19 : ∀ k ∈ [19], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 19 0 = T25.Near.NearH19.r := by decide +kernel
  rw [e]; exact T25.Near.NearV19.valley List45.TT known

theorem one8 : ∀ k ∈ [8], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 8 0 = T25.Near.NearH8.r := by decide +kernel
  rw [e]; exact T25.Near.NearV8.valley List45.TT known

theorem one10 : ∀ k ∈ [10], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 10 0 = T25.Near.NearH10.r := by decide +kernel
  rw [e]; exact T25.Near.NearV10.valley List45.TT known

theorem one7 : ∀ k ∈ [7], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 7 0 = T25.Near.NearH7.r := by decide +kernel
  rw [e]; exact T25.Near.NearV7.valley List45.TT known

theorem one2 : ∀ k ∈ [2], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 2 0 = T25.Near.NearH2.r := by decide +kernel
  rw [e]; exact T25.Near.NearV2.valley known

theorem one0 : ∀ k ∈ [0], Valley List45.TT (FL25.getD k 0) := by
  intro k hk; obtain rfl := List.mem_singleton.1 hk
  have e : FL25.getD 0 0 = T25.Near.NearH0.r := by decide +kernel
  rw [e]; exact T25.Near.NearV0.valley known

/-- the numbers of the hulls in the list `FL25` -/
def DT : List ℕ := HC1.PN1.Lnear_0 ++ ([12] ++ ([16] ++ ([26] ++ ([36] ++ ([136] ++ (HC1.PN2.Lnear_0 ++ ([70] ++ ([89] ++ ([44] ++ ([55] ++ ([56] ++ ([46] ++ ([109] ++ ([104] ++ ([239] ++ ([115] ++ ([86] ++ ([72] ++ ([77] ++ ([112] ++ ([45] ++ ([43] ++ ([58] ++ ([92] ++ ([63] ++ ([83] ++ ([91] ++ ([93] ++ ([214] ++ ([209] ++ ([71] ++ ([47] ++ ([29] ++ ([53] ++ ([32] ++ ([31] ++ ([52] ++ ([116] ++ ([228] ++ ([144] ++ ([54] ++ ([76] ++ ([78] ++ ([145] ++ ([102] ++ ([88] ++ ([22] ++ ([4] ++ ([80] ++ ([41] ++ ([66] ++ ([39] ++ ([57] ++ ([24] ++ ([221] ++ ([67] ++ ([48] ++ ([220] ++ ([37] ++ ([61] ++ ([90] ++ ([17] ++ ([84] ++ ([79] ++ ([51] ++ ([65] ++ ([23] ++ ([75] ++ ([42] ++ ([60] ++ ([123] ++ ([28] ++ ([129] ++ ([38] ++ ([33] ++ ([30] ++ ([27] ++ ([148] ++ ([35] ++ ([69] ++ ([9] ++ ([180] ++ ([68] ++ ([147] ++ ([50] ++ ([59] ++ ([49] ++ ([15] ++ ([25] ++ ([74] ++ ([105] ++ ([120] ++ ([167] ++ ([171] ++ ([5] ++ ([226] ++ ([62] ++ ([34] ++ ([20] ++ ([73] ++ ([162] ++ ([223] ++ ([227] ++ ([237] ++ ([64] ++ ([21] ++ ([3] ++ ([94] ++ ([85] ++ ([14] ++ ([18] ++ ([6] ++ ([1] ++ ([82] ++ ([11] ++ ([40] ++ ([13] ++ ([19] ++ ([8] ++ ([10] ++ ([7] ++ ([2] ++ ([0] ++ [])))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
theorem treeD : ∀ k ∈ DT, Valley List45.TT (FL25.getD k 0) :=
  List.forall_mem_append.2 ⟨T25.Gen.Cnear.valleyN1 known List45.TT,
  List.forall_mem_append.2 ⟨one12,
  List.forall_mem_append.2 ⟨one16,
  List.forall_mem_append.2 ⟨one26,
  List.forall_mem_append.2 ⟨one36,
  List.forall_mem_append.2 ⟨one136,
  List.forall_mem_append.2 ⟨T25.Gen.Cnear.valleyN2 known List45.TT,
  List.forall_mem_append.2 ⟨one70,
  List.forall_mem_append.2 ⟨one89,
  List.forall_mem_append.2 ⟨one44,
  List.forall_mem_append.2 ⟨one55,
  List.forall_mem_append.2 ⟨one56,
  List.forall_mem_append.2 ⟨one46,
  List.forall_mem_append.2 ⟨one109,
  List.forall_mem_append.2 ⟨one104,
  List.forall_mem_append.2 ⟨one239,
  List.forall_mem_append.2 ⟨one115,
  List.forall_mem_append.2 ⟨one86,
  List.forall_mem_append.2 ⟨one72,
  List.forall_mem_append.2 ⟨one77,
  List.forall_mem_append.2 ⟨one112,
  List.forall_mem_append.2 ⟨one45,
  List.forall_mem_append.2 ⟨one43,
  List.forall_mem_append.2 ⟨one58,
  List.forall_mem_append.2 ⟨one92,
  List.forall_mem_append.2 ⟨one63,
  List.forall_mem_append.2 ⟨one83,
  List.forall_mem_append.2 ⟨one91,
  List.forall_mem_append.2 ⟨one93,
  List.forall_mem_append.2 ⟨one214,
  List.forall_mem_append.2 ⟨one209,
  List.forall_mem_append.2 ⟨one71,
  List.forall_mem_append.2 ⟨one47,
  List.forall_mem_append.2 ⟨one29,
  List.forall_mem_append.2 ⟨one53,
  List.forall_mem_append.2 ⟨one32,
  List.forall_mem_append.2 ⟨one31,
  List.forall_mem_append.2 ⟨one52,
  List.forall_mem_append.2 ⟨one116,
  List.forall_mem_append.2 ⟨one228,
  List.forall_mem_append.2 ⟨one144,
  List.forall_mem_append.2 ⟨one54,
  List.forall_mem_append.2 ⟨one76,
  List.forall_mem_append.2 ⟨one78,
  List.forall_mem_append.2 ⟨one145,
  List.forall_mem_append.2 ⟨one102,
  List.forall_mem_append.2 ⟨one88,
  List.forall_mem_append.2 ⟨one22,
  List.forall_mem_append.2 ⟨one4,
  List.forall_mem_append.2 ⟨one80,
  List.forall_mem_append.2 ⟨one41,
  List.forall_mem_append.2 ⟨one66,
  List.forall_mem_append.2 ⟨one39,
  List.forall_mem_append.2 ⟨one57,
  List.forall_mem_append.2 ⟨one24,
  List.forall_mem_append.2 ⟨one221,
  List.forall_mem_append.2 ⟨one67,
  List.forall_mem_append.2 ⟨one48,
  List.forall_mem_append.2 ⟨one220,
  List.forall_mem_append.2 ⟨one37,
  List.forall_mem_append.2 ⟨one61,
  List.forall_mem_append.2 ⟨one90,
  List.forall_mem_append.2 ⟨one17,
  List.forall_mem_append.2 ⟨one84,
  List.forall_mem_append.2 ⟨one79,
  List.forall_mem_append.2 ⟨one51,
  List.forall_mem_append.2 ⟨one65,
  List.forall_mem_append.2 ⟨one23,
  List.forall_mem_append.2 ⟨one75,
  List.forall_mem_append.2 ⟨one42,
  List.forall_mem_append.2 ⟨one60,
  List.forall_mem_append.2 ⟨one123,
  List.forall_mem_append.2 ⟨one28,
  List.forall_mem_append.2 ⟨one129,
  List.forall_mem_append.2 ⟨one38,
  List.forall_mem_append.2 ⟨one33,
  List.forall_mem_append.2 ⟨one30,
  List.forall_mem_append.2 ⟨one27,
  List.forall_mem_append.2 ⟨one148,
  List.forall_mem_append.2 ⟨one35,
  List.forall_mem_append.2 ⟨one69,
  List.forall_mem_append.2 ⟨one9,
  List.forall_mem_append.2 ⟨one180,
  List.forall_mem_append.2 ⟨one68,
  List.forall_mem_append.2 ⟨one147,
  List.forall_mem_append.2 ⟨one50,
  List.forall_mem_append.2 ⟨one59,
  List.forall_mem_append.2 ⟨one49,
  List.forall_mem_append.2 ⟨one15,
  List.forall_mem_append.2 ⟨one25,
  List.forall_mem_append.2 ⟨one74,
  List.forall_mem_append.2 ⟨one105,
  List.forall_mem_append.2 ⟨one120,
  List.forall_mem_append.2 ⟨one167,
  List.forall_mem_append.2 ⟨one171,
  List.forall_mem_append.2 ⟨one5,
  List.forall_mem_append.2 ⟨one226,
  List.forall_mem_append.2 ⟨one62,
  List.forall_mem_append.2 ⟨one34,
  List.forall_mem_append.2 ⟨one20,
  List.forall_mem_append.2 ⟨one73,
  List.forall_mem_append.2 ⟨one162,
  List.forall_mem_append.2 ⟨one223,
  List.forall_mem_append.2 ⟨one227,
  List.forall_mem_append.2 ⟨one237,
  List.forall_mem_append.2 ⟨one64,
  List.forall_mem_append.2 ⟨one21,
  List.forall_mem_append.2 ⟨one3,
  List.forall_mem_append.2 ⟨one94,
  List.forall_mem_append.2 ⟨one85,
  List.forall_mem_append.2 ⟨one14,
  List.forall_mem_append.2 ⟨one18,
  List.forall_mem_append.2 ⟨one6,
  List.forall_mem_append.2 ⟨one1,
  List.forall_mem_append.2 ⟨one82,
  List.forall_mem_append.2 ⟨one11,
  List.forall_mem_append.2 ⟨one40,
  List.forall_mem_append.2 ⟨one13,
  List.forall_mem_append.2 ⟨one19,
  List.forall_mem_append.2 ⟨one8,
  List.forall_mem_append.2 ⟨one10,
  List.forall_mem_append.2 ⟨one7,
  List.forall_mem_append.2 ⟨one2,
  List.forall_mem_append.2 ⟨one0,
  fun _ h => absurd h List.not_mem_nil⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem seven : ∀ p ∈ S7, Done FL25 fun x y => x = p.1 ∧ y = p.2 := fun p hp =>
  sevenD p (List.contains_iff_mem.1 (List.all_eq_true.1 (by decide +kernel : (S7.all fun p => D7.contains p) = true) p hp))

theorem eight : ∀ p ∈ S8, C8.Shut8 fun x y z => z = 1 ∧ (x, y) = p := fun p hp =>
  eightD p (List.contains_iff_mem.1 (List.all_eq_true.1 (by decide +kernel : (S8.all fun p => D8.contains p) = true) p hp))

theorem tree : ∀ r ∈ FL25, Valley List45.TT r := by
  intro r hr; obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hr
  have l : FL25.length = 248 := by decide +kernel
  have c : ((List.range 248).all fun k => DT.contains k) = true := by decide +kernel
  have := treeD k (List.contains_iff_mem.1 (List.all_eq_true.1 c k (List.mem_range.2 (l ▸ hk))))
  rwa [List.getD_eq_getElem _ _ hk] at this

end T25.Fin

/-- **The main theorem**: the solution of the Thomson problem for 25 points. -/
theorem T25.thomson25 : T25.Thm25 := T25.Balls45.main T25.Fin.seven T25.Fin.eight T25.Fin.tree

#print axioms T25.thomson25
