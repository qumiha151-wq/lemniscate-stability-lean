import SolitonClassification.Excess.PeakControl

/-! # Endpoint and motion estimates along all near-minimal sequences -/

noncomputable section
open Filter Set MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 480000

namespace ClosedSimilarity.Limits
namespace Excess

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

namespace Narrow
variable (f : Narrow p C)
include f

theorem trial (i : e^2=1) :
    let d := f.side i
    Trial d (18*C^3*mesh p^2) (stopAngle p C)
      (pos1 (d.U 0) p.b) (vel1 (d.U 0) p.b) := by
  have u := f.cp
  have v := mesh_pos p
  apply linearTrial (by positivity)
  intro t j
  refine (residual_error p ((f.side i).U t) t).trans ?_
  have l : p.b^2≤(C*mesh p)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) f.speed 2
  have a := mul_le_mul l (f.cap i t) (norm_nonneg _) (sq_nonneg _)
  have b := mul_le_mul f.speed (f.crude i j).1 (norm_nonneg _) (by positivity)
  have k := pow_le_pow_right₀ f.large (by decide : 2≤3)
  linarith only [a,b,mul_le_mul_of_nonneg_right k (sq_nonneg (mesh p))]

theorem refined (i : e^2=1) (j : x ∈ Icc 0 (stopAngle p C)) :
    let d := f.side i
    ‖d.V x-vel1 (d.U 0) p.b x‖ ≤ 72*C^3*mesh p^2+C*mesh p^3/cos x^2 ∧
    ‖d.U x-pos1 (d.U 0) p.b x‖ ≤ 145*C^3*mesh p^2 := by
  have u := f.cp
  have v := mesh_pos p
  obtain ⟨M,w,k⟩ := f.budget i
  obtain ⟨a,b⟩ := w.compare (f.central i) f.angle_pos (f.trial i) x j
  have e := f.cosine j
  have h : C≤C^3 := by simpa only [pow_one] using pow_le_pow_right₀ f.large (by decide : 1≤3)
  constructor
  · refine a.trans (add_le_add ?_ (div_le_div_of_nonneg_right k (by positivity)))
    linarith only [mul_le_mul_of_nonneg_left (quarter_bound (j.2.trans_lt f.angle_lt))
      (by positivity : 0≤C^3*mesh p^2)]
  · have l := (div_le_div_of_nonneg_right k (v.le.trans e)).trans (cube_over v u.le e)
    linarith only [l,b,mul_le_mul_of_nonneg_right h (sq_nonneg (mesh p))]

theorem radius_close (i : e^2=1) (j : x ∈ Icc 0 (stopAngle p C)) :
    |(f.side i).r x-cos x|≤13*C*mesh p := by
  have t := (mesh_pos p).trans_le (f.cosine j)
  have v := (abs_norm_sub_norm_le _ _).trans (f.crude i j).2
  rwa [Dial.V_norm,Complex.norm_real,Real.norm_eq_abs,abs_of_pos t] at v
end Narrow

end

/-! ## Control both projections of the comparison endpoints -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

theorem sin_gap (a : 0≤x) (b : x<π/2) : 1-sin x≤cos x^2 := by
  linarith only [Real.sin_sq_add_cos_sq x,
    mul_nonneg (quarter_sin a b) (sub_nonneg.mpr (Real.sin_le_one x))]

theorem sin_gap_linear (a : 0≤x) (b : x<π/2) : 1-sin x≤cos x :=
  (sin_gap a b).trans (by nlinarith only [cos_plus a b,cos_le_one x])

theorem norm_projection (z : ℂ) : ‖z‖≤z.re+‖z-1‖^2/2 := by
  have h : ‖z-1‖^2=‖z‖^2-2*z.re+1 := by
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq]
    simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
    ring
  linarith only [h,sq_nonneg (‖z‖-1)]

namespace Narrow
variable (f : Narrow p C)
include f

theorem cut_real (i : e^2=1) :
    |((f.side i).U (stopAngle p C)).re-1|≤1300*C^3*mesh p^2 := by
  let X := stopAngle p C
  have u := f.cp
  have v := mesh_pos p
  have h := (Complex.abs_re_le_norm _).trans (f.refined i (right_mem_Icc.mpr f.angle_pos.le)).2
  rw [Complex.sub_re,pos1_re,f.stop_cos] at h
  have a := abs_le.mp h
  have b := sin_gap f.angle_pos.le f.angle_lt
  rw [f.stop_cos] at b
  have g := mul_le_mul_of_nonneg_right (abs_le.mp (f.real_side i)).2
    (by positivity : 0≤30*C*mesh p)
  have l := mul_le_mul_of_nonneg_right (abs_le.mp (f.real_side i)).1
    (by positivity : 0≤30*C*mesh p)
  have s := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ f.large (by decide : 2≤3))
    (sq_nonneg (mesh p))
  have t : 0≤C^2*mesh p^2 := by positivity
  exact abs_le.mpr ⟨by linarith only [a.1,l,b,s,t],
    by linarith only [a.2,g,Real.sin_le_one X,s,t]⟩

theorem cut_near (i : e^2=1) :
    ‖(f.side i).U (stopAngle p C)-1‖≤47*C*mesh p := by
  have h := sin_gap_linear f.angle_pos.le f.angle_lt
  rw [f.stop_cos] at h
  have k : ‖(↑(sin (stopAngle p C)):ℂ)-1‖≤30*C*mesh p := by
    rw [←Complex.ofReal_one,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (sin_le_one _))]
    linarith only [h]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    ((add_le_add (f.crude i (right_mem_Icc.mpr f.angle_pos.le)).1 k).trans_eq (by ring))

theorem cut_norm (i : e^2=1) :
    ‖(f.side i).U (stopAngle p C)‖≤1+2500*C^3*mesh p^2 := by
  have s := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ f.large (by decide : 2≤3))
    (sq_nonneg (mesh p))
  have t : 0≤C^2*mesh p^2 := by positivity
  refine (norm_projection _).trans ?_
  linarith only [(abs_le.mp (f.cut_real i)).2,pow_le_pow_left₀ (norm_nonneg _) (f.cut_near i) 2,s,t]

end Narrow

end

/-! ## Every sequence attaining the leading lower bound admits the comparison -/

section

variable {e s t x y b a κ δ M R X ε : ℝ} {p : Profile} {z : Motion}

variable {d : Dial}

variable {B K C u v : ℝ}

variable {P : ℕ → Profile}

theorem mesh_limit (i : Tendsto (fun n => (P n).A) atTop atTop) :
    Tendsto (fun n => mesh (P n)) atTop (𝓝 0) :=
  ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp i).inv_tendsto_atTop

theorem physical_bounds (l : 0≤B) (k : magnitude p≤B^2) :
    |p.b|≤2*B*mesh p ∧ |(initial p).im|≤B*mesh p := by
  unfold magnitude at k
  have g : |pitch p|≤B := by nlinarith only [l,k,sq_abs (pitch p),sq_nonneg (offset p)]
  have j : |offset p|≤B := by nlinarith only [l,k,sq_abs (offset p),sq_nonneg (pitch p)]
  rw [pitch,abs_mul,abs_div,abs_mul,abs_of_pos pi_pos,abs_of_pos (raise_pos p),
    abs_of_pos (by norm_num : (0:ℝ)<4)] at g
  rw [offset,abs_mul,abs_of_pos (raise_pos p)] at j
  have q := raise_pos p
  rw [mesh,←div_eq_mul_inv,←div_eq_mul_inv,le_div_iff₀ q,le_div_iff₀ q]
  have r := mul_le_mul_of_nonneg_right (show 2≤π by linarith only [pi_gt_three])
    (mul_nonneg (abs_nonneg p.b) q.le)
  exact ⟨by linarith only [g,r],j⟩

theorem eventual_narrow (i : Tendsto (fun n => (P n).A) atTop atTop)
    (l : Tendsto (fun n => (P n).length) atTop (𝓝 minLength)) :
    ∀ᶠ C in atTop, ∀ᶠ n in atTop, Narrow (P n) C := by
  obtain ⟨M,g⟩ := accuracy
  let B := |cStar|+1
  have h : cStar^2<B^2 := by unfold B;nlinarith only [sq_abs cStar,abs_nonneg cStar]
  have m := (quantization_A (P:=P) i l).2
  have v : ∀ᶠ n in atTop, magnitude (P n)<B^2 := m.eventually (gt_mem_nhds h)
  filter_upwards [eventually_ge_atTop placeBound,eventually_ge_atTop (M*(√2*omega0)),
    eventually_ge_atTop B,eventually_ge_atTop (4*B*placeBound)] with C u r b t
  have a : Tendsto (fun n => 100*C*mesh (P n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (mesh_limit i).const_mul (100*C)
  filter_upwards [v,a.eventually (gt_mem_nhds zero_lt_one)] with n y z
  obtain ⟨o,e⟩ := physical_bounds (by unfold B;positivity) y.le
  have j := (mesh_pos (P n)).le
  refine ⟨⟨⟨M,g,r⟩,u,?_,z⟩,e.trans (mul_le_mul_of_nonneg_right b j)⟩
  linarith only [mul_le_mul_of_nonneg_right t j,
    mul_le_mul_of_nonneg_right o (zero_le_one.trans place_large)]

end

end Excess

end ClosedSimilarity.Limits

#print axioms ClosedSimilarity.Limits.Excess.Narrow.refined
#print axioms ClosedSimilarity.Limits.Excess.Narrow.radius_close
#print axioms ClosedSimilarity.Limits.Excess.Narrow.cut_real
#print axioms ClosedSimilarity.Limits.Excess.Narrow.cut_near
#print axioms ClosedSimilarity.Limits.Excess.Narrow.cut_norm
#print axioms ClosedSimilarity.Limits.Excess.eventual_narrow
