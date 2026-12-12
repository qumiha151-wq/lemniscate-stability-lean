import LengthGrowth.ActualFlow.JoinSplit
import LengthGrowth.ActualFlow.JoinReflect
import LengthGrowth.ActualFlow.JoinMult

/-! The moving-domain forcing space is represented by a projection on a
single fixed L² space. Split and reassemble exactly before estimating errors. -/

noncomputable section
open MeasureTheory Set Filter Topology
namespace LengthGrowth.RotatingFront.Rows.Join
set_option maxHeartbeats 750000
open Edge

variable {L : ℝ → ℝ}
  (R : Reflect L) (S : Mult (fun t => split (L t)) 1)
  (W : Mult (fun t => cutoff (L t)) 1)

def Reflect.clip (R : Reflect L) : Forcing →L[ℂ] Forcing := R.T.comp R.T

theorem Reflect.clip_bound (R : Reflect L) : ‖R.clip‖ ≤ 1 :=
  (R.T.opNorm_comp_le _).trans (by simpa using mul_le_mul R.bound R.bound (norm_nonneg _) zero_le_one)

theorem Reflect.idem (R : Reflect L) (f : Forcing) : R.clip (R.clip f) = R.clip f :=
  R.cube (R.T f)

theorem Reflect.clip_real (R : Reflect L) (f : Forcing) :
    realLoad (R.clip f) = R.clip (realLoad f) := by
  change realLoad (R.T (R.T f)) = _
  rw [R.real,R.real]
  rfl

theorem left_exact (hL : ∀ t, 1 ≤ L t) (g : Forcing) :
    W.T (S.T g) = S.T g := by
  apply Lp.ext
  filter_upwards [W.formula (S.T g),S.formula g] with t ht he
  apply Lp.ext
  filter_upwards [ht,he] with x hx hf
  rw [hx,hf,← mul_assoc,← Complex.ofReal_mul,cutoff_split (hL t)]

theorem left_inside (hL : ∀ t, 1 ≤ L t) (g : Forcing) :
    R.clip (S.T g) = S.T g := by
  apply Lp.ext
  filter_upwards [R.twice (S.T g),S.formula g] with t ht he
  apply Lp.ext
  filter_upwards [ht,he] with x hx hf
  change R.T (R.T (S.T g)) t x = _
  rw [hx]
  split_ifs with h
  · rfl
  · rw [hf,split_zero (hL t) (show 11 * L t / 20 ≤ x by linarith [hL t])]
    simp

theorem right_exact (hL : ∀ t, 1 ≤ L t) (g : Forcing) :
    W.T (R.T (g - S.T g)) = R.T (g - S.T g) := by
  apply Lp.ext
  filter_upwards [W.formula (R.T (g - S.T g)),R.formula (g - S.T g),
    Lp.coeFn_sub g (S.T g),S.formula g] with t ht he hs hf
  apply Lp.ext
  filter_upwards [ht,he,mirror_eventually (L t) hf,
    mirror_eventually (L t) (Lp.coeFn_sub (g t) (S.T g t))] with y hy hm hp hq
  rw [hy,hm]
  split_ifs with h
  · rw [hs,Pi.sub_apply,hq h,Pi.sub_apply,hp h]
    have e := cutoff_split_right (hL t) (L t-y)
    rw [sub_sub_cancel] at e
    have ec := congrArg Complex.ofReal e
    push_cast at ec
    rw [← one_sub_mul,← mul_assoc,ec]
  · rw [mul_zero]

/-- The two coordinate systems act directly on the same fixed space.
Truncating a padded input twice has the same effect as truncating it once. -/
theorem partition (hL : ∀ t, 1 ≤ L t) (g : Forcing) :
    W.T (S.T g) + R.T (W.T (R.T (g - S.T g))) = R.clip g := by
  rw [left_exact S W hL,right_exact R S W hL]
  change S.T g + R.clip (g - S.T g) = _
  rw [map_sub,left_inside R S hL]
  abel

end LengthGrowth.RotatingFront.Rows.Join

#print axioms LengthGrowth.RotatingFront.Rows.Join.partition
