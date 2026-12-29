import T25.LaneE3
import T25.LaneE4
/-! The star of a vertex of the triangulation, read off the rows in one lane: the key of `keyW` is the key of the word of that vertex
(from some neighbour on, in one of the two directions). -/
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas

/-- the key of a list of degrees -/
def keyOf (w : List Nat) : Nat := Nat.xor 1 ((w.length - 4) * 2 ^ 14 + wordOf (fun i => w.getD i 0 - 4) w.length)

/-- the letters of a key -/
def keyLen (x : Nat) : Nat := 4 + (Nat.xor 1 x) / 2 ^ 14
def keyDeg (x : Nat) : List Nat := (List.range (keyLen x)).map fun i => 4 + (Nat.xor 1 x) / 4 ^ (6 - i) % 4

/-- the word can be read off the key -/
theorem keyDeg_keyOf {w : List Nat} (h4 : 4 ≤ w.length) (h7 : w.length ≤ 7) (hw : ∀ d ∈ w, 4 ≤ d ∧ d ≤ 7) : keyDeg (keyOf w) = w := by
  have x : Nat.xor 1 (keyOf w) = (w.length - 4) * 2 ^ 14 + wordOf (fun i => w.getD i 0 - 4) w.length := by
    unfold keyOf; show 1 ^^^ (1 ^^^ _) = _; rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have lt := wordOf_lt (d := fun i => w.getD i 0 - 4) (fun i => by
    show w.getD i 0 - 4 ≤ 3
    by_cases c : i < w.length
    · rw [List.getD_eq_getElem _ _ c]; have := hw _ (List.getElem_mem c); omega
    · rw [List.getD_eq_default _ _ (by omega)]; omega) w.length
  have len : keyLen (keyOf w) = w.length := by unfold keyLen; rw [x]; omega
  unfold keyDeg; rw [len, x]
  refine List.ext_getElem (by simp) fun i a b => ?_
  simp only [List.getElem_map, List.getElem_range]
  have g : ∀ i (h : i < w.length), 4 ≤ w[i] ∧ w[i] ≤ 7 := fun i h => hw _ (List.getElem_mem h)
  have e : ∀ i (h : i < w.length), w.getD i 0 = w[i] := fun i h => List.getD_eq_getElem _ _ h
  clear x lt len a
  obtain ⟨n, hn⟩ : ∃ n, w.length = n := ⟨_, rfl⟩
  have g0 := g 0 (by omega); have g1 := g 1 (by omega); have g2 := g 2 (by omega); have g3 := g 3 (by omega)
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega); have e3 := e 3 (by omega)
  rw [wordOf_eq, e0, e1, e2, e3]
  rcases (by omega : w.length = 4 ∨ w.length = 5 ∨ w.length = 6 ∨ w.length = 7) with q | q | q | q
  · simp only [q]; norm_num
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> norm_num <;> omega
  · have g4 := g 4 (by omega); have e4 := e 4 (by omega)
    simp only [q, e4]; norm_num
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4) with rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega
  · have g4 := g 4 (by omega); have e4 := e 4 (by omega); have g5 := g 5 (by omega); have e5 := e 5 (by omega)
    simp only [q, e4, e5]; norm_num
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5) with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega
  · have g4 := g 4 (by omega); have e4 := e 4 (by omega); have g5 := g 5 (by omega); have e5 := e 5 (by omega); have g6 := g 6 (by omega); have e6 := e 6 (by omega)
    simp only [q, e4, e5, e6]; norm_num
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num <;> omega

theorem keyOf_inj {w w' : List Nat} (h4 : 4 ≤ w.length) (h7 : w.length ≤ 7) (hw : ∀ d ∈ w, 4 ≤ d ∧ d ≤ 7) (h4' : 4 ≤ w'.length) (h7' : w'.length ≤ 7)
    (hw' : ∀ d ∈ w', 4 ≤ d ∧ d ≤ 7) (e : keyOf w = keyOf w') : w = w' := by
  rw [← keyDeg_keyOf h4 h7 hw, e, keyDeg_keyOf h4' h7' hw']

/-- lane `l` shows the complete star of the vertex `v`; `φ` names the vertices of the labels -/
structure StarAt (T : Atlas) (φ : Nat → Label) (v : Label) (l : Nat) (N : Nat → Nat) (l1 l0 Nv : Nat) : Prop where
  rng : ∀ b, (ln Nv l).testBit b = true → 1 ≤ b ∧ b ≤ 25
  inj : ∀ b c, (ln Nv l).testBit b = true → (ln Nv l).testBit c = true → φ b = φ c → b = c
  nb : ∀ w, T.edge v w ↔ ∃ b, (ln Nv l).testBit b = true ∧ φ b = w
  row : ∀ b c, (ln Nv l).testBit b = true → (ln Nv l).testBit c = true → ((ln (N b) l).testBit c = true ↔ T.edge (φ b) (φ c))
  deg : ∀ b, (ln Nv l).testBit b = true → Gen.deg T (φ b) = 4 + letr (ln l1 l) (ln l0 l) b

variable {T : Atlas} {φ : Nat → Label} {v u : Label} {k l : Nat} {N : Nat → Nat} {l1 l0 Nv f1 f0 : Nat}

/-- the cycle of the labels -/
theorem StarAt.cyc (S : StarAt T φ v l N l1 l0 Nv) (r : T.Regular) (pure : T.Pure) (e : T.edge v u) (h7 : (T.nbr v).card ≤ 7) :
    ∃ y : Nat → Nat, (∀ i, φ (y i) = T.ringAt v u i) ∧ (∀ i, (ln Nv l).testBit (y i) = true) ∧ Cyc l N Nv (T.nbr v).card y := by
  choose y hy using fun i => (S.nb _).mp (ringAt_edge r e i)
  refine ⟨y, fun i => (hy i).2, fun i => (hy i).1, r.degree v, h7, fun i _ => S.rng _ (hy i).1, fun i j hi hj q => ?_, fun b => ⟨fun q => ?_, ?_⟩, fun i j hi hj => ?_⟩
  · refine ringAt_injOn r e (by simpa using hi) (by simpa using hj) ?_
    rw [← (hy i).2, ← (hy j).2, q]
  · have : φ b ∈ (Finset.range (T.nbr v).card).image (T.ringAt v u) := by rw [ringAt_image r e, mem_nbr]; exact (S.nb _).mpr ⟨b, q, rfl⟩
    obtain ⟨i, hi, f⟩ := Finset.mem_image.mp this
    exact ⟨i, Finset.mem_range.mp hi, S.inj _ _ (hy i).1 q ((hy i).2.trans f)⟩
  · rintro ⟨i, -, rfl⟩; exact (hy i).1
  · rw [S.row _ _ (hy i).1 (hy j).1, (hy i).2, (hy j).2]; exact Gen.ring_adj r pure e hi hj

/-- the key is the key of the word -/
theorem StarAt.key (S : StarAt T φ v l N l1 l0 Nv) (r : T.Regular) (pure : T.Pure) (hN : ∀ i, Ok k (N i) ∧ Lo (N i))
    (h1 : Ok k l1) (h2 : Lo l1) (h3 : Ok k l0) (h4 : Lo l0) (h5 : Ok k Nv) (h6 : Lo Nv) (hf1 : ∀ l, ln f1 l ≤ 1) (hf0 : ∀ l, ln f0 l ≤ 1) (ho1 : Ok k f1) (ho0 : Ok k f0)
    (hl : l < 2 ^ k) (hh : (T.nbr v).card = 4 + 2 * ln f1 l + ln f0 l) :
    ∃ u, T.edge v u ∧ (ln (keyW (ones k) N l1 l0 Nv f1 f0) l = keyOf ((T.word v u).map (min · 7)) ∨ ln (keyW (ones k) N l1 l0 Nv f1 f0) l = keyOf ((T.word v u).map (min · 7)).reverse) := by
  have h7 : (T.nbr v).card ≤ 7 := by have := hf1 l; have := hf0 l; omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) (r.degree v))
  have e := mem_nbr.mp hu
  obtain ⟨y, y1, y2, H⟩ := S.cyc r pure e h7
  obtain ⟨p, s, hp, hs, q⟩ := key_ok hN h1 h2 h3 h4 h5 h6 hf1 hf0 ho1 ho0 hl H hh
  obtain ⟨u', e', t⟩ := Gen.ring_turn r pure e hp hs
  have a : ln (keyW (ones k) N l1 l0 Nv f1 f0) l = keyOf (((List.range (T.nbr v).card).map fun i => (T.nbr (T.ringAt v u ((p + s * i) % (T.nbr v).card))).card).map (min · 7)) := by
    rw [q]; unfold keyOf
    rw [List.length_map, List.length_map, List.length_range]
    refine congrArg (fun z => Nat.xor 1 (((T.nbr v).card - 4) * 2 ^ 14 + z)) (wordOf_congr fun i hi => ?_)
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_map, List.getElem_range, ← y1]
    have := S.deg _ (y2 ((p + s * i) % (T.nbr v).card)); unfold Gen.deg at this; rw [this]; omega
  exact ⟨u', e', t.imp (fun t => by rw [a, t]) (fun t => by rw [a, t, List.map_reverse])⟩

end T25.Lane
