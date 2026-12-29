import T25.FaceKernel8
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Order.Ring.GeomSum

/-! # The packed test of the signs is sound

`outOK` of `T25/FaceKernel8.lean` implies the check `outOK0` that reads all coefficients. -/
namespace T25.Face.K
open T25.Two

/-- The mask by recursion, for the proofs. -/
private def signMask (w : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (1 <<< w) + (signMask w n <<< (w+1))

private theorem mask_geom (w n : Nat) : signMask w n = (∑ k ∈ Finset.range n, (2^(w+1))^k) * 2^w := by
  induction n with
  | zero => simp [signMask]
  | succ n ih =>
    rw [signMask, ih, Finset.sum_range_succ', Nat.shiftLeft_eq, Nat.shiftLeft_eq]
    simp only [pow_succ (2^(w+1)), ← Finset.sum_mul]
    ring

private theorem signs_eq (w n : Nat) : signs w n = signMask w n := by
  rw [mask_geom, signs, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.shiftLeft_eq, one_mul, one_mul, pow_mul,
    ← Nat.geomSum_eq (by have := Nat.one_le_two_pow (n := w); rw [pow_succ]; omega) n]

private theorem peel (w n v : Nat)
    (hz : v &&& signMask w (n+1) = 0) :
    v % (2^(w+1)) < 2^w ∧ (v / 2^(w+1)) &&& signMask w n = 0 := by
  let b := 2^(w+1)
  have hp : 2^w < b := by dsimp [b]; rw [pow_succ]; have := Nat.two_pow_pos w; omega
  have hm : signMask w (n+1) = 2^w + b * signMask w n := by simp [signMask,b,Nat.shiftLeft_eq,Nat.mul_comm]
  have low := congrArg (fun k : Nat => k % b) hz
  have high := congrArg (fun k : Nat => k / b) hz
  rw [hm] at low high
  simp only [b,Nat.and_mod_two_pow,Nat.add_mul_mod_self_left,Nat.zero_mod] at low
  rw [Nat.mod_eq_of_lt hp] at low
  simp only [b,Nat.and_div_two_pow,Nat.zero_div] at high
  have bp : 0 < b := Nat.two_pow_pos _
  rw [Nat.add_mul_div_left _ _ bp,Nat.div_eq_of_lt hp,Nat.zero_add] at high
  refine ⟨?_,high⟩
  let u := v % b
  have ub : u < 2^w*2 := by simpa [u,b,pow_succ] using Nat.mod_lt v bp
  change u &&& 2^w = 0 at low
  rw [Nat.and_two_pow] at low
  by_contra hn
  have hu : u.testBit w = true := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt (Nat.le_of_not_lt hn) (by simpa [pow_succ] using ub)
  simp [hu, Nat.two_pow_pos] at low

private theorem readDigits (w n v : Nat) (hz : v &&& signMask w n = 0) (hv : v < (2^(w+1))^n) :
  let t := unp (2^(w+1)) (2^w) n (v : Int)
  t.2 = true ∧ t.1.all (fun x => decide (0 ≤ x)) = true ∧
  (n ≠ 0 → v % (2^(w+1)) ≠ 0 → posList t.1 = true) := by
  induction n generalizing v with
  | zero => have : v=0 := by simpa using hv
            subst v; simp [unp]
  | succ n ih =>
    let b := 2^(w+1)
    let d := v%b
    let q := v/b
    have bp : 0 < b := Nat.two_pow_pos _
    obtain ⟨hd,hq⟩ := peel w n v hz
    have hq' : q < b^n := (Nat.div_lt_iff_lt_mul bp).mpr (by simpa [b,pow_succ] using hv)
    have spl : (v:Int) = (d:Int) + (b:Int)*(q:Int) := by exact_mod_cast (Nat.mod_add_div v b).symm
    have hb : (b:Int)=2^(w+1) := by simp [b]
    have dd : ((v:Int)+2^w) % (2^(w+1)) - 2^w = (d:Int) := by
      rw [spl,←hb,show (d:Int)+b*q+2^w = (d+2^w)+b*q by ring,Int.add_mul_emod_self_left]
      have hd' : (d:Int)<2^w := by exact_mod_cast hd
      rw [Int.emod_eq_of_lt (by positivity) (by rw [hb,pow_succ]; omega)]
      ring
    have qq : ((v:Int)-d) / 2^(w+1) = q := by
      rw [spl,add_sub_cancel_left,←hb,Int.mul_ediv_cancel_left _ (by exact_mod_cast bp.ne')]
    have ht := ih q hq hq'
    simp only [unp,dd,qq]
    rcases e : unp (2^(w+1)) (2^w) n (q:Int) with ⟨l,ok⟩
    simp only [e] at ht
    refine ⟨ht.1, ?_, ?_⟩
    · simp [ht.2.1]
    · intro _ h; have hp : 0 < (d:Int) := by exact_mod_cast Nat.pos_of_ne_zero h
      simpa only [posList,Bool.and_eq_true,decide_eq_true_eq] using And.intro hp ht.2.1

private theorem pos_sound {w n : Nat} {a : PK} (h : posF w n a = true) : posPK (2^(w+1)) (2^w) n a = true := by
  simp only [posF,signs_eq,Bool.and_eq_true,decide_eq_true_eq,Nat.blt_eq,Nat.beq_eq] at h
  obtain ⟨hs,ha,hd,hv,hm⟩ := h
  simp only [Nat.shiftLeft_eq,Nat.one_mul,Nat.and_two_pow_sub_one_eq_mod] at hs hd hv
  change 0 < a.v.toNat &&& (2^(w+1)-1) at hd
  rw [Nat.and_two_pow_sub_one_eq_mod] at hd
  rw [Nat.pow_mul] at hv
  have hn : n ≠ 0 := by
    rintro rfl
    have hv0 : a.v.toNat = 0 := by simpa using hv
    simp [hv0] at hd
  have ht := readDigits w n a.v.toNat hm hv
  rw [Int.toNat_of_nonneg ha] at ht
  simp only [posPK]
  rcases e : unp (2^(w+1)) (2^w) n a.v with ⟨l,ok⟩
  simp only [e] at ht
  exact Bool.and_eq_true_iff.mpr ⟨by simpa using hs,Bool.and_eq_true_iff.mpr ⟨ht.1,ht.2.2 hn hd.ne'⟩⟩

private theorem cuts_sound {w n p d a c} (h : cutsF w (2^(w+1)) n p d a c = true) :
    posCutsK (2^(w+1)) (2^w) n p d a c = true := by
  induction c generalizing a with
  | nil => rw [cutsF] at h; exact pos_sound h
  | cons b cs ih =>
    simp only [cutsF,Bool.and_eq_true] at h
    simp only [posCutsK,Bool.and_eq_true]
    exact ⟨h.1,pos_sound h.2.1,ih h.2.2⟩

private theorem on_sound {w n p d a c} (h : onF w (2^(w+1)) (2^w) n p d a c = true) :
    posOn (2^(w+1)) (2^w) n p d a c = true := by
  unfold onF at h; unfold posOn
  rcases e : unp ((2:Int)^(w+1)) (2^w) n p.v with ⟨l,k⟩
  simp only [e,Bool.and_eq_true] at h ⊢
  exact ⟨h.1,h.2.1,cuts_sound h.2.2⟩

private theorem one_sound {w h e f c} (hc : oneF w (2^(w+1)) (2^w) h e f c = true) :
    oneOut (2^(w+1)) (2^w) h e f c = true := by
  simp only [oneF,Bool.and_eq_true] at hc
  exact Bool.and_eq_true_iff.mpr ⟨on_sound hc.1,hc.2⟩

/-- The packed check implies the check that reads the coefficients. -/
theorem outOK0_of {X Y : Int} {p h c0 c1 c2 c3} (hc : outOK X Y p h c0 c1 c2 c3 = true) :
    outOK0 X Y p h c0 c1 c2 c3 = true := by
  simp only [outOK,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨hY,hc⟩ := hc
  generalize Nat.log2 Y.toNat = w at hY hc
  have hY : Y = 2^w := by rw [hY, Nat.shiftLeft_eq, one_mul]; simp
  simp only [outF,Bool.and_eq_true,beq_iff_eq] at hc
  obtain ⟨a,hX,c,d,e,f,g⟩ := hc
  have hX : X = 2^(w+1) := by rw [hX, hY, pow_succ]; ring
  subst hX; subst hY
  simp only [outOK0,Bool.and_eq_true,beq_iff_eq]
  exact ⟨a,by rw [pow_succ]; ring,c,one_sound d,one_sound e,one_sound f,one_sound g⟩
end T25.Face.K
#print axioms T25.Face.K.outOK0_of
