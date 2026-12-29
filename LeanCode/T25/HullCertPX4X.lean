import T25.HullCertTree
import T25.HullCertPFree
import T25.GenC00T
import T25.GenC01T
import T25.GenC11T
import T25.GenC21T
import T25.NearV248
import T25.NearV249
import T25.NearV250
import T25.NearV251
set_option Elab.async false
set_option linter.all false
set_option maxRecDepth 100000
noncomputable section
/-! # Hulls of the classes that a search tree over boxes excludes. The vertices of the row have the numbers of the hull. -/
namespace T25.HC1.PX4
open T25.HC1
theorem h248 (h07 : Known) : ∀ k ∈ [200], Gen.NoHull (Gen.hullAt Gen.C11.HB30 k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk
  exact Gen.noHull_of_valley h07 (r := Near.NearH248.r) (l := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (by decide +kernel) fun TT => Near.NearV248.valley TT h07
def L11_30 : List Nat := [200]
theorem all11_30 (h07 : Known) : ∀ k ∈ L11_30, Gen.NoHull (Gen.hullAt Gen.C11.HB30 k) :=
  (h248 h07)
theorem h249 (h07 : Known) : ∀ k ∈ [64], Gen.NoHull (Gen.hullAt Gen.C21.HB119 k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk
  exact Gen.noHull_of_valley h07 (r := Near.NearH249.r) (l := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (by decide +kernel) fun TT => Near.NearV249.valley TT h07
def L21_119 : List Nat := [64]
theorem all21_119 (h07 : Known) : ∀ k ∈ L21_119, Gen.NoHull (Gen.hullAt Gen.C21.HB119 k) :=
  (h249 h07)
theorem h250 (h07 : Known) : ∀ k ∈ [44], Gen.NoHull (Gen.hullAt Gen.C01.HB3 k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk
  exact Gen.noHull_of_valley h07 (r := Near.NearH250.r) (l := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (by decide +kernel) fun TT => Near.NearV250.valley TT h07
def L01_3 : List Nat := [44]
theorem all01_3 (h07 : Known) : ∀ k ∈ L01_3, Gen.NoHull (Gen.hullAt Gen.C01.HB3 k) :=
  (h250 h07)
theorem h251 (h07 : Known) : ∀ k ∈ [90], Gen.NoHull (Gen.hullAt Gen.C00.HH k) := fun k hk => by
  obtain rfl := List.mem_singleton.mp hk
  exact Gen.noHull_of_valley h07 (r := Near.NearH251.r) (l := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25]) (by decide +kernel) fun TT => Near.NearV251.valley TT h07
def L00 : List Nat := [90]
theorem all00 (h07 : Known) : ∀ k ∈ L00, Gen.NoHull (Gen.hullAt Gen.C00.HH k) :=
  (h251 h07)
end T25.HC1.PX4
#print axioms T25.HC1.PX4.all11_30
#print axioms T25.HC1.PX4.all21_119
#print axioms T25.HC1.PX4.all01_3
#print axioms T25.HC1.PX4.all00
