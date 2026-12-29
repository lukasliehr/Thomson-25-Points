import T25.GenWScale
import T25.GenBlk
/-! From closed roots to the hulls that a class leaves open, for a test that is a property `P` of the triangulation.

`T25/GenWRoot.lean` has the same with `Never J`. For the lanes the test of a finished hull uses a statement about the hull of a minimizer that is not of this form,
so `P` is arbitrary here. At the end `P T` is: the hull of the minimizer (or its mirror image) is `T`, and `T` is not on the list. -/
noncomputable section
namespace T25.Lane
open T25.Hull27 T25.Hull27.Atlas T25.Gen CAP
open T25.GenW hiding Cls
open Finset CaseGeometry
open scoped Classical
variable {C : GenW.Cls} {P : Atlas → Prop} {N : List ℕ} {X Y Z : Gen.Cls} {T : Atlas}

/-- No triangulation with `P` has a root with the word `r`. -/
def ClosedP (C : GenW.Cls) (P : Atlas → Prop) (N : List ℕ) (r : List ℕ) : Prop := ∀ (T : Atlas) (s : ℕ → Label → ℕ) (v0 : Label), Ctx T GenW.z0 GenW.free0 → Gen.Cap T → GenW.Slk T s v0 C →
  (∀ k, 4 ≤ k → k ≤ 7 → num T k = cn N k) → P T → ¬GenW.Has T v0 r
def ShutsP (C : GenW.Cls) (P : Atlas → Prop) (N : List ℕ) (R : List (List ℕ)) : Prop := ∀ r ∈ R, ClosedP C P N r
theorem ShutsP.nil : ShutsP C P N [] := fun _ h => absurd h (by simp)
theorem ShutsP.append {R S : List (List ℕ)} (h : ShutsP C P N R) (k : ShutsP C P N S) : ShutsP C P N (R ++ S) := fun x hx => (List.mem_append.mp hx).elim (h x) (k x)
/-- the roots may be sorted in another way -/
theorem ShutsP.sub {R S : List (List ℕ)} (h : ShutsP C P N R) (k : (S.all fun r => R.any fun q => decide (q = r)) = true) : ShutsP C P N S := fun x hx => by
  obtain ⟨q, hq, e⟩ := List.any_eq_true.mp (List.all_eq_true.mp k x hx)
  exact of_decide_eq_true e ▸ h q hq

/-- the search of a class with further valid tables `D` -/
def SearchP (D : List Gen.Cls) (P : Atlas → Prop) (C0 : Gen.Cls) (N : List ℕ) : Prop :=
  ∀ (T : Atlas) (s : Label → ℕ), Input T s C0 N → (∀ E ∈ D, Valid T E) → P T → P (Gen.flip T) → False

/-- **The search of a class from a vertex of degree 7** -/
theorem roots_okP {D : List Gen.Cls} {R : List (List ℕ)} (tab : tabChk4 C = true) (der : derOK C (cn N 7) X Y Z = true)
    (hY : Y ∈ X :: D) (hZ : Z ∈ X :: D) (cl : ShutsP C P N R) (cm : cover7 C N R = true) (n0 : 0 < cn N 7) : SearchP D P X N := by
  intro T s I val no no2
  have cap := I.cap
  have I0 : Ctx T GenW.z0 GenW.free0 := ⟨I.sphere, I.pure, I.conn, I.ctx.reg, by simp [GenW.z0]⟩
  have val : ∀ E ∈ X :: D, Valid T E := fun E hE => (List.mem_cons.mp hE).elim (fun e => e ▸ ⟨s, I.both, I.sum⟩) (val E)
  obtain ⟨sY, bY, sumY⟩ := val Y hY
  obtain ⟨sZ, bZ, sumZ⟩ := val Z hZ
  obtain ⟨v0, d0, sumW⟩ := GenW.pick (T := T) s (I.cnt 7 (by norm_num) le_rfl) n0
  have K := slk_of I0 cap d0 tab der I.both bY bZ I.sum sumY sumZ (sumW.trans I.sum)
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < (T.nbr v0).card by rw [← cap.deg]; omega)
  have e : T.edge v0 u := mem_nbr.mp hu
  obtain ⟨r, hr, h⟩ := cover7_ok cm I0 cap K e I.cnt
  rcases GenW.Has.imgs I0 h ⟨u, e, rfl⟩ with h | h
  · exact cl r hr T _ v0 I0 cap K I.cnt no h
  · have I1 : ∀ s', Ctx T s' ⟨∑ v, s' v, .row 0⟩ := fun s' => ⟨I.sphere, I.pure, I.conn, I.ctx.reg, le_rfl⟩
    have K2 := slk_of (T := Gen.flip T) I0.flip I.flip.cap d0 tab der (Both.flip I.ctx I.both) (Both.flip (I1 _) bY) (Both.flip (I1 _) bZ) I.sum sumY sumZ
      (show ∑ v, GenW.sW T s (cn N 7) v0 v ≤ X.B from sumW.trans I.sum)
    exact cl r hr (Gen.flip T) _ v0 I0.flip I.flip.cap K2 I.flip.cnt no2 h

/-- a property of the hulls of minimizers of the class and of their mirror images, for hulls that are not on the list -/
def Holds (P : Atlas → Prop) (HH nH a b : ℕ) : Prop := ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b →
  ∀ T, (T = A.atlas ∨ T = Gen.flip A.atlas) → NoFit HH nH T → P T

/-- **A searched class**: the certificate gives the table `CK`, the search uses `C0` with `q` units of `CK` as one unit. The hull of a minimizer is on the list. -/
theorem among_of (h07 : Known) {HH nH n5 n6 a b q : ℕ} {n K : ℕ → ℕ} {C : T25.Cls.CD} {O : List ℕ} {C0 CK : Gen.Cls} {D : List Gen.Cls} (h : SearchP D P C0 [a, n5, n6, b])
    (S : Slack C O n K a b CK.B CK.t) (sc : scaleOK q C0 CK = true) (e1 : n5 = n 1) (e2 : n6 = n 2) (p : Holds P HH nH a b)
    (val : ∀ E ∈ D, ∀ Y, minimizes Y → ∀ A : Faceted Y, (∀ v, (A.atlas.nbr v).card ≤ 7) → Cls.cn A.atlas 0 = a → Cls.cn A.atlas 3 = b → Valid A.atlas E) :
    Among HH nH a b := fun Y hY A h7 ha hb => by
  subst e1 e2
  by_contra k
  have no : NoFit HH nH A.atlas := by
    intro j hj; constructor <;> intro h <;> exact k ⟨j, hj, by tauto⟩
  exact h _ _ (scale_input sc (S.input h07 hY A h7 ha hb)) (fun E hE => val E hE Y hY A h7 ha hb) (p Y hY A h7 ha hb _ (.inl rfl) no)
    (p Y hY A h7 ha hb _ (.inr rfl) fun j hj => ⟨(no j hj).2, (no j hj).1⟩)
end T25.Lane
#print axioms T25.Lane.roots_okP
#print axioms T25.Lane.among_of
