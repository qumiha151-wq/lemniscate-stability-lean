import LengthGrowth.Scale.Filtered

/-! Varying the window radius and recovering the whole length. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff ComplexConjugate
namespace LengthGrowth.Scale
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

def radial (u : ℝ) := ρ u - ρ₁ u*u

theorem cradial : Continuous radial := cρ.sub (cρ₁.mul continuous_id)

theorem radial_bd {u : ℝ} (hu : u ∈ band) : |radial u| ≤ 302 := by
  have a : |ρ u| ≤ 2 := by rw [abs_of_nonneg (ρpos u)]; exact ρcap hu
  exact (abs_sub_bd a (abs_mul_bd (mild1.cap u hu) (stripe hu))).trans (by norm_num)

def scan (w e : ℝ → ℝ) (r x : ℝ) :=
  ∫ u in (-1:ℝ)..1, w u * e (x-r*u)

def loadR (e : ℝ → ℝ) (r x : ℝ) := r*scan radial e r x

theorem scan_c {w e : ℝ → ℝ} (cw : Continuous w) (ce : Continuous e) :
    Joint (scan w e) :=
  c_joint (f:=fun r x u => w u * e (x-r*u)) ((cw.comp continuous_snd).mul
    (ce.comp ((continuous_snd.comp continuous_fst).sub
      ((continuous_fst.comp continuous_fst).mul continuous_snd)))) _ _

theorem scan_i {w e : ℝ → ℝ} (cw : Continuous w) (ce : Continuous e) (r x : ℝ) :
    IntervalIntegrable (fun u => w u * e (x-r*u)) volume (-1:ℝ) 1 :=
  (cw.mul (ce.comp (continuous_const.sub (continuous_const.mul continuous_id)))).intervalIntegrable ..

theorem load_c {e : ℝ → ℝ} (ce : Continuous e) : Joint (load e) :=
  (continuous_fst.pow 2).mul (scan_c cρ ce)
theorem loadR_c {e : ℝ → ℝ} (ce : Continuous e) : Joint (loadR e) :=
  continuous_fst.mul (scan_c cradial ce)

theorem loadR_bound {e : ℝ → ℝ} (ce : Continuous e) (ne : ∀ x, 0 ≤ e x)
    {r : ℝ} (hr : 0 ≤ r) (x : ℝ) : |loadR e r x| ≤ r*(302*vol e r x) := by
  rw [loadR,abs_mul,abs_of_nonneg hr]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [← Real.norm_eq_abs,vol,← intervalIntegral.integral_const_mul]
  apply mean_bound (continuous_const.mul
    (ce.comp (continuous_const.sub (continuous_const.mul continuous_id))))
  intro u hu
  simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (ne _),Pi.mul_apply,Function.comp_apply]
  exact mul_le_mul_of_nonneg_right (radial_bd hu) (ne _)

def radTerm (e' : ℝ → ℝ) (r x u : ℝ) := ρ u * (-u * e' (x-r*u))

theorem radTerm_c {e' : ℝ → ℝ} (h : Continuous e') (x : ℝ) :
    Joint (fun r => radTerm e' r x) :=
  (cρ.comp continuous_snd).mul (continuous_snd.neg.mul
    (h.comp (continuous_const.sub (continuous_fst.mul continuous_snd))))

theorem aveR {e e' : ℝ → ℝ} (ce : Continuous e) (cd : Continuous e')
    (d : ∀ y, HasDerivAt e (e' y) y) (r x : ℝ) :
    HasDerivAt (fun s => ave e s x) (∫ u in (-1:ℝ)..1, radTerm e' r x u) r := by
  apply param_all (f:=fun s u => ρ u*e (x-s*u)) (df:=fun s => radTerm e' s x)
  · exact (cρ.comp continuous_snd).mul (ce.comp
      (continuous_const.sub (continuous_fst.mul continuous_snd)))
  · exact radTerm_c cd x
  · intro s u
    apply (((d (x-s*u)).comp s (((hasDerivAt_id' s).mul_const u).const_sub x)).const_mul
      (ρ u)).congr_deriv
    unfold radTerm
    ring
  · norm_num

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

theorem radial_parts {e e' : ℝ → ℝ} (ce : Continuous e) (cd : Continuous e')
    (d : ∀ y, HasDerivAt e (e' y) y) (r x : ℝ) :
    2*ave e r x + r*(∫ u in (-1:ℝ)..1, radTerm e' r x u) - scan radial e r x = 0 := by
  let f := fun u => ρ u*u * e (x-r*u)
  let g := fun u => 2*(ρ u * e (x-r*u)) + r*radTerm e' r x u - radial u*e (x-r*u)
  have j (u : ℝ) : HasDerivAt f (g u) u := by
    apply (((dρ u).mul (hasDerivAt_id' u)).mul
      ((d (x-r*u)).comp u ((hasDerivAt_const_mul r).const_sub x))).congr_deriv
    simp only [Pi.mul_apply,Function.comp_apply,g,radTerm,radial]
    ring
  have c := (scan_i cρ ce r x).const_mul (2:ℝ)
  have b := ((right (radTerm_c cd x) r).intervalIntegrable (μ:=volume) (-1:ℝ) 1).const_mul r
  have w := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u _ => j u) ((c.add b).sub (scan_i cradial ce r x))
  unfold g at w
  rw [intervalIntegral.integral_sub (c.add b) (scan_i cradial ce r x),
    intervalIntegral.integral_add c b,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at w
  simpa only [ave,scan,f,kρ.lo,kρ.hi,zero_mul,sub_zero] using w

theorem load_deriv {e e' : ℝ → ℝ} (ce : Continuous e) (cd : Continuous e')
    (d : ∀ y, HasDerivAt e (e' y) y) (r x : ℝ) :
    HasDerivAt (fun s => load e s x) (loadR e r x) r := by
  apply (((hasDerivAt_id' r).pow 2).mul (aveR ce cd d r x)).congr_deriv
  unfold loadR
  norm_num
  linarith only [congrArg (fun z => r*z) (radial_parts ce cd d r x)]

def weightR (e : ℝ → ℝ) (r x : ℝ) := slopeχ (load e r x)/2*loadR e r x

theorem c_weightR {e : ℝ → ℝ} (ce : Continuous e) : Joint (weightR e) :=
  ((csχ.comp (load_c ce)).div_const _).mul (loadR_c ce)

theorem visible_deriv {e e' : ℝ → ℝ} {L : ℝ} (hl : 0 < L) (ce : Continuous e)
    (cd : Continuous e') (d : ∀ y, HasDerivAt e (e' y) y) (r : ℝ) :
    HasDerivAt (visible e L) (∫ x in (0:ℝ)..L, weightR e r x) r := by
  apply param_all (f:=fun s x => χ (load e s x)) (df:=weightR e)
    (cχ.comp (load_c ce)) (c_weightR ce) _ hl.le
  exact fun s x => (dχ _).comp s (load_deriv ce cd d s x)

theorem visible_cont {e : ℝ → ℝ} (ce : Continuous e) (L : ℝ) :
    Continuous (visible e L) := c_int (f:=fun s x => χ (load e s x))
      (cχ.comp (load_c ce)) _ _

end

section

open Real MeasureTheory
open scoped Interval

open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

theorem weightR_bd {e : ℝ → ℝ} (ce : Continuous e) (ne : ∀ x, 0 ≤ e x)
    {r N : ℝ} (hr : 0 < r) (f : CutBound N) (x : ℝ) :
    -weightR e r x ≤ stretch N*r*vol e r x := by
  have j : |slopeχ (load e r x)/2| ≤ N/2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_div_of_nonneg_right (f.s _) (by norm_num)
  apply (neg_le_abs _).trans
  apply (abs_mul_bd j (loadR_bound ce ne hr.le x)).trans
  have v : 0 ≤ vol e r x :=
    intervalIntegral.integral_nonneg_of_forall (by norm_num) (fun _ => ne _)
  have d : 151*N ≤ stretch N := by
    unfold stretch
    nlinarith only [f.one,sq_nonneg (N-1)]
  linarith only [mul_le_mul_of_nonneg_right d (mul_nonneg hr.le v)]

theorem weightR_off {e : ℝ → ℝ} {r x : ℝ} (a : quiet ≤ load e r x) :
    -weightR e r x ≤ 0 := by
  have j : 2*width < load e r x := lt_of_lt_of_le
    (by norm_num [width,quiet] : 2*width < quiet) a
  simp [weightR,sχ_hi j]

namespace Curve
variable {p : Arc V} {L r : ℝ} (h : Curve p L)
include h

theorem radial_estimate (y : Tuning) (hr : 0 < r) :
    -(∫ x in (0:ℝ)..L, weightR p.e r x) ≤
      stretch y.N * (2*r) * layer y.b (2*r) (portion L y.a p.e p.e) := by
  rw [← intervalIntegral.integral_neg]
  exact y.q.radial_length h.ce p.en hr h.pos.le h.pe (stretch_nn y.N)
    (w:=fun x => -weightR p.e r x) (right (c_weightR h.ce) r).neg
    (fun x _ => weightR_bd h.ce p.en hr y.cut x) (fun _ g => weightR_off g)

theorem radial_rate (y : Tuning) (hr : 0 < r) :
    ∃ z : ℝ, HasDerivAt (fun R => visible p.e L (R/2)) z r ∧
    -z ≤ stretch y.N*r*layer y.b r (portion L y.a p.e p.e) := by
  have u := (visible_deriv h.pos h.ce h.ces h.es (r/2)).comp r
    ((hasDerivAt_id' r).div_const 2)
  refine ⟨_,u,?_⟩
  have w := h.radial_estimate y (half_pos hr)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at w
  have m := layer_nonneg y.q.b0.le hr.le (P:=portion L y.a p.e p.e)
    (fun s _ => portion_nn h.pos.le y.q.a0 p.en s)
  linarith only [w,mul_nonneg (mul_nonneg (stretch_nn y.N) hr.le) m]

end Curve

end

end LengthGrowth.Scale
