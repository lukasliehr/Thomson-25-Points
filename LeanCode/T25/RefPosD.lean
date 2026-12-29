import T25.RefData
import T25.RefPosK
import T25.PackPsd

/-! The packed matrix of `T25/RefPosK.lean` consists of the numbers of `T25/RefData.lean`. -/

namespace T25.Ref
open Finset
set_option maxRecDepth 100000
/-- Twice the midpoint of the entry `(k, l)`, in units of `10 ^ (-6)`. -/
def midZ (k l : Fin 24) : ℤ := 2 * lo k l + wd k l - 200000000
/-- The sum of the widths of the row `k`. -/
def wdS (n k : Nat) : Nat := Nat.rec (motive := fun _ => Nat) 0 (fun j s => Nat.add s (wd k j)) n
theorem wdS_eq (n k : Nat) : (wdS n k : ℤ) = ∑ j : Fin n, (wd k j : ℤ) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (wd k j : ℤ))]
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_range_succ, ← ih]; exact Nat.cast_add _ _
theorem ent_eq : ∀ k l : Fin 24, Pd.ent posP posA k l = 2 ^ 39 * (midZ k l - if k = l then (wdS 24 k : ℤ) + 20000 else 0) := by
  decide +kernel
theorem lo_symm : ∀ k l : Fin 24, lo k l = lo l k := by decide +kernel
theorem wd_symm : ∀ k l : Fin 24, wd k l = wd l k := by decide +kernel
end T25.Ref
