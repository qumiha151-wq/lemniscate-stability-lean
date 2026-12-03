import SolitonClassification.MirrorAxisCollision
import SolitonClassification.RationalSeamMotion
import SolitonClassification.SixfoldActualHalfArc
import Mathlib.Data.Int.GCD

noncomputable section
open Set Complex SolitonClassification.Rotating ClosedSimilarity.SixfoldSector
namespace ClosedSimilarity.AxisReturn.Sixfold.Tape

/-- Each strict intermediate mirror line meets the first open half arc at
a point with a distinct second material parameter on the closed curve. -/
theorem intermediate_mirror_self_intersection {u : Triple} (hu : u∈box) {δ : ℝ}
    (root : residual δ u=0) {p q : ℕ} (cop : p.Coprime q) (hq : 0<q)
    (hol : (q:ℝ)*(2*δ)=(p:ℝ)*(2*Real.pi)) (small : δ<Real.pi)
    {i : ℕ} (ipos : 0 < i) (ilt : i < p) :
    ∃n : ℤ,∃s∈Ioo 0 (u 2),
      (phase (-((i:ℝ)*Real.pi/q))*Geometry.plotted u s).im=0 ∧
      (s:AddCircle ((q:ℝ)*(2*u 2)))≠((-s+(n:ℝ)*(2*u 2):ℝ):AddCircle ((q:ℝ)*(2*u 2))) ∧
      (rotatingX (seed u) s,rotatingY (seed u) s)=
        (rotatingX (seed u) (-s+(n:ℝ)*(2*u 2)),rotatingY (seed u) (-s+(n:ℝ)*(2*u 2))) := by
  let β:=(i:ℝ)*Real.pi/q
  let n:=(i:ℤ)*Nat.gcdA p q
  let m:= -(i:ℤ)*Nat.gcdB p q
  have bez : (1:ℤ)=(p:ℤ)*Nat.gcdA p q+(q:ℤ)*Nat.gcdB p q := by
    simpa only [cop.gcd_eq_one,Nat.cast_one] using Nat.gcd_eq_gcd_ab p q
  have rz : n*(p:ℤ)=(i:ℤ)+m*(q:ℤ) := by
    dsimp only [n,m]
    linear_combination -(i:ℤ)*bez
  have rel : (n:ℝ)*(p:ℝ)=(i:ℝ)+(m:ℝ)*(q:ℝ) := by exact_mod_cast rz
  have qp : 0<(q:ℝ) := by exact_mod_cast hq
  have qb : (q:ℝ)*β=(i:ℝ)*Real.pi := by
    dsimp only [β];rw [mul_comm,div_mul_cancel₀ _ qp.ne']
  have qd : (q:ℝ)*δ=(p:ℝ)*Real.pi := by nlinarith [hol]
  have nb : 0<β := div_pos (mul_pos (by exact_mod_cast ipos) Real.pi_pos) qp
  have bδ : β<δ := by
    apply (mul_lt_mul_iff_right₀ qp).mp
    rw [qb,qd]
    apply mul_lt_mul_of_pos_right _ Real.pi_pos
    exact_mod_cast ilt
  have angle : (n:ℝ)*(2*δ)=2*β+(m:ℝ)*(2*Real.pi) := by
    apply (mul_right_inj' qp.ne').mp
    linear_combination 2*(n:ℝ)*qd + 2*Real.pi*rel - 2*qb
  have turn (s : ℝ) : Geometry.plotted u (s+(n:ℝ)*(2*u 2))=phase (2*β)*Geometry.plotted u s := by
    rw [plotted_int_shift hu root,angle,phase_full_turn]
  obtain ⟨r0,r1⟩:=sixfold_seam_radii hu
  obtain ⟨s,hs,line,distinct,same⟩:=mirror_axis_collision q n (time_positive hu) nb bδ small
    (plotted_continuous u) (Geometry.plotted_reflect u) turn
    ⟨u 0,r0,Geometry.plotted_start u⟩
    ⟨-rotatingP (seed u) (u 2),neg_pos.mpr r1,plotted_end_for_angle root⟩
  refine ⟨n,s,hs,line,distinct,Prod.ext ?_ ?_⟩
  · simpa only [Geometry.plotted_coord] using congrArg Complex.im same
  · exact neg_injective (by simpa only [Geometry.plotted_coord] using congrArg Complex.re same)

end ClosedSimilarity.AxisReturn.Sixfold.Tape
#print axioms ClosedSimilarity.AxisReturn.Sixfold.Tape.intermediate_mirror_self_intersection
