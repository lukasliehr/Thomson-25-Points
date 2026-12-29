import T25.HullsRest
import T25.EightG3
import T25.BelowNine
import T25.EightC241c
import T25.EightE755
import T25.EightP0144
import T25.EightP0455
import T25.EightP2768
import T25.EightP5544
import T25.EightP6744
import T25.EightP7711
import T25.EightP7722
import T25.EightP7733
import T25.EightP8c2b
import T25.EightQ0200
import T25.EightQ0211
import T25.EightQ0322
import T25.EightQ0536
import T25.EightQ3300
import T25.EightQ3311
import T25.EightQ4422
import T25.EightQ4500
import T25.EightQ4511
import T25.EightQ5626
import T25.EightQ6600
import T25.EightQ6611
import T25.EightQ7c09
import T25.GenKR0066
import T25.GenKR1478
import T25.GenKR5677
import T25.GenKR5c8c
import T25.GenKR7766
import T25.GenKR7777
import T25.GenKR8947

/-! # From the searched classes to all hulls

`S7`, `S8`: the classes `(n4, n7)` without and with one vertex of degree 8 that are searched. All other classes are excluded by certificates. -/
namespace T25
open T25.Gen T25.Cls T25.CaseGeometry

def S7 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (2, 5), (2, 6), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (3, 5), (3, 6), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), (4, 6), (5, 0), (5, 1), (5, 2), (5, 3), (5, 4), (5, 5), (5, 6), (6, 0), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (6, 6), (7, 2), (7, 3), (7, 4), (7, 5)]
def S8 : List (ℕ × ℕ) := [(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (1, 3), (2, 0), (2, 1), (2, 2), (2, 3), (3, 0), (3, 1), (3, 2), (3, 3), (3, 4), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2), (5, 3), (6, 0), (6, 1), (6, 2), (6, 3), (7, 0)]
def R7 : List (ℕ × ℕ × ℕ × ℕ) := [(5, 12, 8, 12), (1, 4, 7, 8), (8, 9, 4, 7), (5, 6, 7, 7), (0, 0, 6, 6), (7, 7, 6, 6), (7, 7, 7, 7)]
def R8 : List (ℕ × ℕ × ℕ × ℕ) := [(8, 12, 2, 11), (2, 7, 6, 8), (0, 4, 5, 5), (5, 7, 5, 5), (0, 1, 4, 4), (6, 7, 4, 4), (2, 2, 4, 4), (5, 5, 4, 4), (7, 7, 1, 1), (7, 7, 2, 2), (7, 7, 3, 3)]
def R88 : List (ℕ × ℕ × ℕ × ℕ) := [(7, 12, 0, 9), (0, 5, 3, 6), (5, 6, 2, 6), (0, 3, 2, 2), (0, 2, 0, 0), (0, 2, 1, 1), (4, 5, 0, 0), (4, 5, 1, 1), (3, 3, 0, 0), (3, 3, 1, 1), (4, 4, 2, 2), (6, 6, 0, 0), (6, 6, 1, 1), (13, 13, 10, 10)]

/-- the class (13, 10) with two vertices of degree 8, with the certificate of its neighbours -/
theorem C8.Q1310.top (h07 : Known) : C8.Shut8 fun x y z => (13 ≤ x ∧ x ≤ 13) ∧ (10 ≤ y ∧ y ≤ 10) ∧ (2 ≤ z ∧ z ≤ 2) := by
  have W : C8.CapOK C8.Q7c09.C [4, 5, 6, 7, 8] (fun e => [13, 0, 0, 12].getD e 0) C8.Q7c09.Kc := { C8.Q7c09.st_ok with room := by decide +kernel }
  refine C8.shut_cap (G := 583817058) C8.Q7c09.ok W (by decide +kernel) ?_ h07
  intro a b c d e h1 h2 h3
  obtain ⟨⟨h4, h5⟩, ⟨h6, h7⟩, h8, h9⟩ := h3
  refine ⟨⟨.inl (by decide), .inl (by decide), .inl (by decide), .inl (by decide), .inl (by decide)⟩, ?_, ?_⟩
  · show a ≤ 13 ∧ b ≤ 0 ∧ c ≤ 0 ∧ d + e ≤ 12; omega
  · show 583817058 ≤ a * 14580514 + b * 20330690 + c * 26115297 + d * 31899909 + e * 37738961; omega

theorem C8.nd_le25 {Y : Config} (A : Faceted Y) (h : ℕ) : C8.nd A h ≤ 25 := (Finset.card_le_univ _).trans_eq (Fintype.card_fin 25)
/-- the pair is in the rectangle -/
abbrev InR (r : ℕ × ℕ × ℕ × ℕ) (x y : ℕ) : Prop := (r.1 ≤ x ∧ x ≤ r.2.1) ∧ (r.2.2.1 ≤ y ∧ y ≤ r.2.2.2)

theorem r7 (h07 : Known) : ∀ r ∈ R7, Shut (InR r) := by
  intro r hr; simp only [R7, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun Y hY A h q => GenKR5c8c.shut h07 Y hY A h (by dsimp only [InR] at q; omega)
  · exact fun Y hY A h q => GenKR1478.shut h07 Y hY A h (by dsimp only [InR] at q; omega)
  · exact fun Y hY A h q => GenKR8947.shut h07 Y hY A h (by dsimp only [InR] at q; omega)
  · exact fun Y hY A h q => GenKR5677.shut h07 Y hY A h (by dsimp only [InR] at q; omega)
  · exact fun Y hY A h q => GenKR0066.shut h07 Y hY A h (by dsimp only [InR] at q; omega)
  · exact fun Y hY A h q => GenKR7766.shut h07 Y hY A h (by dsimp only [InR] at q; omega)
  · exact fun Y hY A h q => GenKR7777.shut h07 Y hY A h (by dsimp only [InR] at q; omega)
theorem r8 (h07 : Known) : ∀ r ∈ R8, C8.Shut8 fun x y z => InR r x y ∧ z = 1 := by
  intro r hr; simp only [R8, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.P8c2b.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.P2768.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.P0455.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.E755.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.P0144.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.P6744.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.C241c.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.P5544.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.P7711.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.P7722.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.P7733.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
theorem r88 (h07 : Known) : ∀ r ∈ R88, C8.Shut8 fun x y z => ((r.1 ≤ x ∧ x ≤ r.2.1) ∧ (r.2.2.1 ≤ y ∧ y ≤ r.2.2.2)) ∧ z = 2 := by
  intro r hr; simp only [R88, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q7c09.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q0536.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q5626.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q0322.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q0200.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q0211.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q4500.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q4511.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q3300.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q3311.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q4422.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q6600.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q6611.top h07 Y hY A h ⟨a, b, by omega, by omega⟩
  · exact fun Y hY A h ⟨⟨a, b⟩, c⟩ => C8.Q1310.top h07 Y hY A h ⟨a, b, by omega, by omega⟩

/-- all pairs with the two inequalities are in the list or in a rectangle -/
def covB (a b : ℕ) (S : List (ℕ × ℕ)) (R : List (ℕ × ℕ × ℕ × ℕ)) : Bool := (List.range 14).all fun x => (List.range 15).all fun y =>
  Nat.blt (a + y) (2 * x) || (Nat.blt (b + x) (2 * y) || (S.any (fun p => Nat.beq p.1 x && Nat.beq p.2 y) ||
    R.any fun r => (Nat.ble r.1 x && Nat.ble x r.2.1) && (Nat.ble r.2.2.1 y && Nat.ble y r.2.2.2)))
theorem covB_ok {a b : ℕ} {S : List (ℕ × ℕ)} {R : List (ℕ × ℕ × ℕ × ℕ)} (ok : covB a b S R = true) (x : ℕ) (hx : x < 14) (y : ℕ) (hy : y < 15)
    (h1 : 2 * x ≤ a + y) (h2 : 2 * y ≤ b + x) : (x, y) ∈ S ∨ ∃ r ∈ R, InR r x y := by
  have c := List.all_eq_true.mp (List.all_eq_true.mp ok x (List.mem_range.mpr hx)) y (List.mem_range.mpr hy)
  rw [Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true] at c
  rcases c with c | c | c | c
  · exact absurd (Nat.blt_eq.mp c) (by omega)
  · exact absurd (Nat.blt_eq.mp c) (by omega)
  · obtain ⟨p, hp, c⟩ := List.any_eq_true.mp c
    rw [Bool.and_eq_true] at c
    obtain ⟨c, d⟩ := c
    exact .inl (Nat.eq_of_beq_eq_true c ▸ Nat.eq_of_beq_eq_true d ▸ hp)
  · obtain ⟨r, hr, c⟩ := List.any_eq_true.mp c
    simp only [Bool.and_eq_true] at c
    exact .inr ⟨r, hr, ⟨Nat.le_of_ble_eq_true c.1.1, Nat.le_of_ble_eq_true c.1.2⟩, Nat.le_of_ble_eq_true c.2.1, Nat.le_of_ble_eq_true c.2.2⟩
theorem cover7 : covB 12 13 S7 R7 = true := by decide +kernel
theorem cover8 : covB 14 10 S8 R8 = true := by decide +kernel

theorem two_eights (h07 : Known) : C8.Shut8 fun _ _ z => 2 ≤ z :=
  C8.two_of h07 (L := R88) (by decide +kernel) (fun Y hY A h z => C8.G3.top h07 Y hY A h
    ⟨⟨Nat.zero_le _, C8.nd_le25 A 4⟩, ⟨Nat.zero_le _, C8.nd_le25 A 7⟩, z, C8.nd_le25 A 8⟩) (r88 h07)

theorem one_eight (h07 : Known) : C8.Shut8 fun x y z => z = 1 ∧ (x, y) ∉ S8 := fun Y hY A h ⟨z, no⟩ => by
  obtain ⟨e1, e2⟩ := C8.counts h07 hY A h
  rcases covB_ok cover8 (C8.nd A 4) (by omega) (C8.nd A 7) (by omega) (by omega) (by omega) with s | ⟨r, hr, c⟩
  · exact no s
  · exact r8 h07 r hr Y hY A h ⟨c, z⟩

/-- **What is left are the searched classes.** -/
theorem hulls_of_searches (h07 : Known) {FL : List ℕ} (seven : ∀ p ∈ S7, Done FL fun x y => x = p.1 ∧ y = p.2)
    (eight : ∀ p ∈ S8, C8.Shut8 fun x y z => z = 1 ∧ (x, y) = p) : AllRows FL := by
  refine hull_of h07 (C8.sdeg ⟨C8.below_nine h07, two_eights h07, one_eight h07, eight⟩)
    (L := S7.map (fun p x y => x = p.1 ∧ y = p.2) ++ R7.map InR) (fun P hP => ?_) fun x y h1 h2 => ?_
  · rcases List.mem_append.mp hP with h | h
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp h; exact seven p hp
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp h; exact done_of (r7 h07 r hr)
  · rcases covB_ok cover7 x (by omega) y (by omega) h1 h2 with s | ⟨r, hr, c⟩
    · exact ⟨_, List.mem_append_left _ (List.mem_map_of_mem s), rfl, rfl⟩
    · exact ⟨_, List.mem_append_right _ (List.mem_map_of_mem hr), c⟩
end T25
#print axioms T25.hulls_of_searches
