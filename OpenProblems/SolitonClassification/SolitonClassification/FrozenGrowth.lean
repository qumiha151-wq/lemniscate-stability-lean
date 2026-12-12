import SolitonClassification.FrozenCancellation
import SolitonClassification.UnstableLimit

/-! Escape of the frozen radial stress from any positive section above one. -/
noncomputable section
set_option maxHeartbeats 1200000
open Set
namespace ClosedSimilarity.FrozenStress.Orbit
variable (z : Orbit)

/-- The projection grows by at least the squared mean transverse velocity
times the length of the interval. -/
theorem transverse_increment {t x : ℝ} (tx : t < x) :
    (z.B x-z.B t)^2 ≤ (x-t)*(z.h x-z.h t) := by
  let c := (z.B x-z.B t)/(x-t)
  let u (s : ℝ) := z.h s - 2*c*z.B s + c^2*s
  have du (s : ℝ) : HasDerivAt u
      ((z.f s+c*z.g s)^2+(c*z.f s)^2) s := by
    apply (((z.h_hasDerivAt s).sub ((z.B_hasDerivAt s).const_mul (2*c))).add
      ((hasDerivAt_id' s).const_mul (c^2))).congr_deriv
    have unit : z.f s^2+z.g s^2=1 := by simpa only [f,g,neg_sq] using z.unit s
    linear_combination -c^2 * unit
  have mon : Monotone u := monotone_of_deriv_nonneg
    (fun s => (du s).differentiableAt)
    (fun s => by rw [(du s).deriv]; positivity)
  have v := mon tx.le
  have a : c*(x-t)=z.B x-z.B t := div_mul_cancel₀ _ (sub_pos.mpr tx).ne'
  have b : c^2*(x-t) ≤ z.h x-z.h t := by
    unfold u at v
    linarith only [v,congrArg (fun w : ℝ => c*w) a]
  rw [← a]
  convert! mul_le_mul_of_nonneg_left b (sub_pos.mpr tx).le using 1
  ring

private theorem projection_growth {t x : ℝ} (tx : t ≤ x) (ht : 1 ≤ z.h t) :
    2*(x-t) ≤ (1.5*z.h x^2-z.P x)-(1.5*z.h t^2-z.P t) := by
  let u (s : ℝ) := 1.5*z.h s^2-z.P s
  have du (s : ℝ) : HasDerivAt u (2*z.h s) s := by
    apply ((((z.h_hasDerivAt s).pow 2).const_mul 1.5).sub (z.P_hasDerivAt s)).congr_deriv
    ring
  apply (convex_Ici t).mul_sub_le_image_sub_of_le_deriv (f:=u)
    (fun y _ => (du y).continuousAt.continuousWithinAt)
    (fun y _ => (du y).differentiableAt.differentiableWithinAt)
    _ t (mem_Ici.mpr le_rfl) x (mem_Ici.mpr tx) tx
  intro y hy
  rw [(du y).deriv]
  have up : z.h t ≤ z.h y := neg_le_neg (z.radial_antitone (mem_Ici.mp (interior_subset hy)))
  linarith only [ht,up]

private theorem projection_upper {x : ℝ} (cap : z.h x ≤ 11) (lo : 1 ≤ z.h x) :
    1.5*z.h x^2 - z.P x ≤ 310+2*z.B x^2 := by
  have st : z.h x^2 + z.B x^2 = (z.k x^2/2)^2 + z.v x^2 := by
    rw [← z.amplitude_sq,← z.stress_unit]
    simp only [h,B,neg_sq]
  have unit : z.f x^2+z.g x^2=1 := by simpa only [f,g,neg_sq] using z.unit x
  have easy : z.k x^2/2 ≤ 62 + z.B x^2/2 := by
    nlinarith only [st,cap,lo,sq_nonneg (z.v x),sq_nonneg (z.k x^2/2-1),
      mul_nonneg (sub_nonneg.mpr cap) (show 0 ≤ z.h x + 11 by linarith only [lo])]
  unfold P
  nlinarith only [cap,lo,unit,easy,sq_nonneg (z.g x),sq_nonneg (z.k x + z.f x),
    mul_nonneg (sub_nonneg.mpr cap) (show 0 ≤ z.h x + 11 by linarith only [lo])]

theorem escape_eleven {s : ℝ} (hs : 1 ≤ z.h s) :
    ∃ x : ℝ, 11 < -z.radial x := by
  by_contra! cap
  let range := z.h '' Ici s
  have bd : BddAbove range := ⟨11,by rintro _ ⟨x,_,rfl⟩; exact cap x⟩
  have ne : range.Nonempty := ⟨z.h s,s,mem_Ici.mpr le_rfl,rfl⟩
  obtain ⟨_,⟨t,st,rfl⟩,near⟩ := exists_lt_of_lt_csSup ne
    (show sSup range-1/4 < sSup range by linarith)
  have ht : 1 ≤ z.h t := hs.trans (neg_le_neg (z.radial_antitone st))
  let x := t+311+4*z.B t^2+|z.P t|
  have tx : t < x := by unfold x; linarith only [sq_nonneg (z.B t),abs_nonneg (z.P t)]
  have hx : 1 ≤ z.h x := ht.trans (neg_le_neg (z.radial_antitone tx.le))
  have xb := le_csSup bd (show z.h x ∈ range from ⟨x,mem_Ici.mpr (le_trans st tx.le),rfl⟩)
  have inc : (z.B x-z.B t)^2 ≤ (x-t)*(1/4) :=
    (z.transverse_increment tx).trans (mul_le_mul_of_nonneg_left
      (by linarith only [near,xb]) (sub_pos.mpr tx).le)
  have low := z.projection_growth tx.le ht
  have high := z.projection_upper (x:=x) (cap x) hx
  have eq : x-t=311+4*z.B t^2+|z.P t| := by unfold x; ring
  nlinarith only [low,high,eq,inc,sq_nonneg (z.B x-2*z.B t),
    sq_nonneg (z.h t),le_abs_self (z.P t)]

end ClosedSimilarity.FrozenStress.Orbit
#print axioms ClosedSimilarity.FrozenStress.Orbit.escape_eleven
