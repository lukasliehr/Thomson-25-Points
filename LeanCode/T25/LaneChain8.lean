import T25.LaneChain
import T25.LaneEnd8
/-! # Lanes: a class with one vertex of degree 8, searched with chains of stored states -/
namespace T25.Lane.Eight
open T25.Hull27
variable {W : GenW.Cls} {P : Atlas → Prop} {N : List ℕ} {R : List (List ℕ)} {B : List ℕ} {X Y Z U : Gen.Cls} {Ct : ℕ → Tab} {S : FL}
variable {I : Nat → Nat → Nat → FL → FL → FL → T25.Lane.GL → Io} {E : Nat → T25.Lane.GL → Nat} {C : Pol} {k : ℕ}
theorem ClsOk8.test0 (H : ClsOk8 W P N Ct I E C) : ClsOk8 W P N Ct I (tst0 E) C := ⟨H.km, H.tab, H.it, fun T v X c n p => tst0_ok (H.test T v X c n p)⟩
/-- **roots with a chain** -/
theorem ClsOk8.chain (H : ClsOk8 W P N Ct I E C) (h1 : C.kn ≤ k) (h2 : k ≤ C.km) (hk : R.length ≤ 2 ^ k) (h : rootsB W N R B S.pl = true) (hB : banksB X Y Z U R B = true)
    (d : Dd I E C (Ck.start k S)) : Shuts8 W P N X Y Z U R :=
  H.none hk h hB fun T σ v0 w s e => chain_ok (loc_liv T σ (budOf W) v0) s e h1 h2 w d
end T25.Lane.Eight
#print axioms T25.Lane.Eight.ClsOk8.chain
