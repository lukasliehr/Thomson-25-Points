import T25.FinLaneU
import T25.FinLaneOk
/-! The program without loops is the program of the proof. -/
noncomputable section
namespace T25.Lane.Hl
theorem finT_eq (one : Nat → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat) → Nat) (lk : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat)
    (O m : Nat) (T : FTab) (q0 : Nat → Nat) (l1 l0 u : Nat) : finT one lk O m T q0 l1 l0 u = sumQ O (fun x => Nat.land (q0 x) (Nat.mul 67108862 O)) l1 l0
    (fun c0 c1 c2 c3 c4 => core one lk O m T (fun x => Nat.land (q0 x) (Nat.mul 67108862 O)) u (pln O (T.rl O l1 l0 c4 c3 c2 c1 c0)) 23 0 0 0 0 0) 25 0 0 0 0 0 := rfl
theorem core_succ (one : Nat → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat) → Nat) (lk : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat)
    (O m : Nat) (T : FTab) (q : Nat → Nat) (u : Nat) (p : Nat → Nat) (n : Nat) : core one lk O m T q u p (n + 1) =
    loopF (one (n + 1) (Qf O p q) (Nx O q (n + 1)) (dgt O p (n + 1)) (Cx O (pc1 p) (n + 1)) (Cx O (pc0 p) (n + 1)) (Nat.land (pc1 p) (q (n + 1))) (Nat.land (pc0 p) (q (n + 1))))
      (fun K f => feed O m lk K f 20) (core one lk O m T q u p n) 8 (actF O (n + 1) q (Nx O q (n + 1))) 0 := rfl
theorem core_congr {one one' : Nat → (Nat → Nat) → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat) → Nat} (lk : Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Nat → Nat → Nat → Nat) → Nat)
    (h : ∀ x, x < 24 → one x = one' x) (O m : Nat) (T : FTab) (q : Nat → Nat) (u : Nat) (p : Nat → Nat) : ∀ n, n < 24 → core one lk O m T q u p n = core one' lk O m T q u p n
  | 0, _ => rfl
  | n + 1, hn => by
    rw [core_succ, core_succ, core_congr lk h O m T q u p n (by omega), h (n + 1) hn]
theorem finV_eq (k m : Nat) (T : FTab) (F : FF) : finV k m T F = fin k m T F := by
  have e : lookV (ones k) k (Nat.shiftLeft 32 k) T.C = lookQ (ones k) k (Nat.shiftLeft 32 k) T.C := by
    funext a b c d S f; exact (lookV_eq _ _ _ _ _ _ _ _ _ _).trans (lookG_eq _ _ _ _ _ _ _ _ _ _)
  unfold finV fin
  rw [e, finT_eq, finT_eq]
  refine congrArg (fun g => sumQ (ones k) _ _ _ g 25 0 0 0 0 0) ?_
  funext c0 c1 c2 c3 c4
  exact congrFun (congrFun (congrFun (congrFun (congrFun (core_congr _ (oneU_eq (ones k)) _ _ _ _ _ _ 23 (by decide)) _) _) _) _) _
end T25.Lane.Hl
#print axioms T25.Lane.Hl.finV_eq
