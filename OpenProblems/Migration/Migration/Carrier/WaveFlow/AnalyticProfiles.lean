import Migration.Carrier.WaveFlow.HalfLineProduct
import Migration.Carrier.WaveFlow.LinearWaves

/-! # Analytic coefficient equations and prescribed harmonic profiles -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace WaveFlow

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Resolve the coefficient equation in a squared amplitude parameter. The
forcing at parameter zero may be nonzero, but is independent of the unknown. -/
theorem coefficient_branch (G : ℝ → E → E) (hG : ContDiff ℝ ω (fun p : ℝ × E => G p.1 p.2))
    (b : E) (hb : ∀ u, G 0 u = b) :
    ∃ H : ℝ → E, H 0 = b ∧ ContDiffAt ℝ ω H 0 ∧ ∀ᶠ z in 𝓝 (0:ℝ), H z = G z (H z) := by
  let F : ℝ × E → E := fun p => p.2 - G p.1 p.2
  let R := ContinuousLinearMap.inr ℝ ℝ E
  have d : ContDiffAt ℝ ω F (0,b) := (contDiff_snd.sub hG).contDiffAt
  have z : (ω : ℕ∞ω) ≠ 0 := by simp
  have i : ((fderiv ℝ F (0,b)).comp R).IsInvertible := by
    have d' : HasFDerivAt (F ∘ R) ((fderiv ℝ F (0,b)).comp R) b :=
      (d.hasStrictFDerivAt z).hasFDerivAt.comp b R.hasFDerivAt
    have e : F ∘ R = fun u => u-b := funext fun u => by
      simp only [Function.comp_apply,F,R,ContinuousLinearMap.inr_apply,hb]
    rw [e] at d'
    have r := d'.unique ((ContinuousLinearMap.id ℝ E).hasFDerivAt.sub_const b)
    rw [r]
    exact ⟨ContinuousLinearEquiv.refl ℝ E,rfl⟩
  refine ⟨d.implicitFunction z i,d.implicitFunction_apply_self z i,
    d.contDiffAt_implicitFunction z i,?_⟩
  filter_upwards [d.eventually_apply_implicitFunction z i] with x h
  exact sub_eq_zero.mp (h.trans (by simp [F,hb]))

omit [CompleteSpace E] in
theorem analytic_error {H : ℝ → E} (h : ContDiffAt ℝ ω H 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in 𝓝 (0:ℝ), ‖H z-H 0‖ ≤ C * |z| := by
  obtain ⟨C,hC,b⟩ := (h.differentiableAt (by simp)).isBigO_sub.exists_pos
  exact ⟨C,hC,by simpa only [sub_zero,Real.norm_eq_abs] using b.bound⟩

end

/-! ## Two prescribed harmonics and all their spatial derivatives -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

def unitLine (a : ℝ) (ha : 0<a) : Line :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun s => (Real.exp (-a*max s 0):ℂ)) (by fun_prop) 1 fun s => by
      rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (le_max_right ..)

namespace Law
variable (L : Law) (h : L ≠ .reverse)

def harmonic (L : Law) (h : L ≠ .reverse) (n : ℤ) (k : n≠0) (j : ℕ) : Waves :=
  (ξ n^j / (strip n:ℂ)) • place n (unitLine (L.rate n) (pos_freq h k))

theorem harmonic_read (n : ℤ) (k : n≠0) (j l : ℕ) (x : ℝ) (ht : 0≤t) :
    read l t x (L.harmonic h n k j) =
      (Real.exp (-L.freq n * t):ℂ) * ξ n^(l+j) * tone n x := by
  have e (c : ℂ) (u : Waves) : read l t x (c • u) = c * read l t x u := by
    apply (read_sum ..).unique
    apply ((read_sum l t x u).mul_left c).congr_fun
    intro m
    simp only [lp.coeFn_smul,Pi.smul_apply,BoundedContinuousFunction.smul_apply,
      smul_eq_mul,mul_left_comm]
  have d : fall t * Real.exp (-L.rate n*t) = Real.exp (-L.freq n*t) := by
    rw [fall_eq ht,←Real.exp_add,rate]
    congr 1
    ring
  rw [harmonic,e,read_place,carrier,← d,pow_add,Complex.ofReal_mul]
  have hn : (strip n:ℂ) ≠ 0 := by exact_mod_cast (strip_pos n).ne'
  have hu : unitLine (L.rate n) (pos_freq h k) t = (Real.exp (-L.rate n*t):ℂ) := by
    change (Real.exp (-L.rate n*max t 0):ℂ) = _
    rw [max_eq_left ht]
  rw [hu]
  field_simp

theorem harmonic_time (n : ℤ) (k : n≠0) (j : ℕ) (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun s => read j s x (L.harmonic h n k 0))
      (-(L.sign:ℂ) * read (j+L.order) t x (L.harmonic h n k 0)) t := by
  have r := (((envelope_deriv (-L.freq n) t).mul_const (ξ n^(j+0))).mul_const (tone n x))
  have d := r.congr_of_eventuallyEq (f₁ := fun s => read j s x (L.harmonic h n k 0)) (by
    filter_upwards [lt_mem_nhds ht] with s hs
    exact harmonic_read L h n k 0 j x (le_of_lt hs))
  apply d.congr_deriv
  rw [harmonic_read L h _ _ _ _ _ ht.le,Complex.ofReal_neg,symbol,Nat.add_zero,
    Nat.add_zero,pow_add]
  ring

def seed (L : Law) (h : L ≠ .reverse) (j : ℕ) : Waves :=
  L.harmonic h 1 (by decide) j - L.harmonic h 2 (by decide) j

theorem seed_jet (j : ℕ) (x : ℝ) (ht : 0≤t) :
    view t x (L.seed h j) = jet j t x (L.seed h 0) := by
  simp only [view,jet_eq,seed,map_sub,harmonic_read L h _ _ _ _ _ ht,zero_add,add_zero]

theorem seed_time (j : ℕ) (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun s => jet j s x (L.seed h 0))
      (-L.sign * jet (j+L.order) t x (L.seed h 0)) t := by
  have r := (harmonic_time L h 1 (by decide) j x ht).sub (harmonic_time L h 2 (by decide) j x ht)
  have d := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t r
  simp only [jet_eq,seed,map_sub]
  apply d.congr_deriv
  simp only [Complex.reCLM_apply,Complex.sub_re,←Complex.ofReal_neg,Complex.re_ofReal_mul]
  ring

end Law

end

/-! ## Profiles combining prescribed harmonics with a decaying correction -/

section
open Frequency
open scoped BoundedContinuousFunction
variable {m n : ℤ} {j k : ℕ} {a b c x y z t s r : ℝ}
variable {f g : Line} {u v : Waves}

def initialShape (x : ℝ) := Real.cos x - Real.cos (2*x)

namespace Law
variable (L : Law) (h : L ≠ .reverse)

theorem seed_value (x : ℝ) (ht : 0≤t) :
    view t x (L.seed h 0) =
      Real.exp (-L.freq 1 * t) * Real.cos x - Real.exp (-L.freq 2 * t) * Real.cos (2*x) := by
  simp only [view,jet_eq,seed,map_sub,harmonic_read L h _ _ _ _ _ ht,zero_add,pow_zero,mul_one,
    Complex.re_ofReal_mul,tone,Complex.exp_ofReal_mul_I_re,
    Int.cast_one,one_mul,Int.cast_ofNat]

theorem seed_start (x : ℝ) : view 0 x (L.seed h 0) = initialShape x := by
  rw [seed_value L h _ le_rfl]
  simp [initialShape]

def profile (L : Law) (h : L ≠ .reverse) (z : ℝ) (u : Waves) :=
  L.seed h 0 + z • L.run u

def shape (L : Law) (h : L ≠ .reverse) (j : ℕ) (hj : j≤L.order) (z : ℝ) (u : Waves) :=
  L.seed h j + z • L.lift j hj u

theorem view_shape (hj : j ≤ L.order) (z : ℝ) (u : Waves) (x : ℝ) (ht : 0≤t) :
    view t x (L.shape h j hj z u) = jet j t x (L.profile h z u) := by
  rw [shape,profile,map_add,map_add,map_smul,map_smul,seed_jet L h _ _ ht,lift_view]

theorem profile_time (z : ℝ) (u : Waves) (j : ℕ) (x : ℝ) (ht : 0<t) :
    HasDerivAt (fun s => jet j s x (L.profile h z u))
      (z * jet j t x u - L.sign * jet (j+L.order) t x (L.profile h z u)) t := by
  simp only [profile,map_add,map_smul,smul_eq_mul]
  apply ((seed_time L h j x ht).add ((L.equation j u x ht).const_mul z)).congr_deriv
  ring

theorem profile_start (z : ℝ) (u : Waves) (x : ℝ) :
    view 0 x (L.profile h z u) = initialShape x + z * view 0 0 (L.run u) := by
  rw [profile,map_add,seed_start,map_smul,smul_eq_mul,initial h]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
theorem shape_smooth (hj : j≤L.order) {r : E → ℝ} {v : E → Waves}
    (hr : ContDiff ℝ ω r) (hv : ContDiff ℝ ω v) :
    ContDiff ℝ ω (fun y => L.shape h j hj (r y) (v y)) :=
  contDiff_const.add (hr.smul ((L.lift j hj).contDiff.comp hv))

theorem profile_smooth {r : ℝ → Waves} (hr : ContDiffAt ℝ ω r z) :
    ContDiffAt ℝ ω (fun y => L.profile h y (r y)) z :=
  contDiffAt_const.add (contDiffAt_id.smul (L.run.contDiff.contDiffAt.comp z hr))

end Law

end

end WaveFlow

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.WaveFlow.coefficient_branch
#print axioms MigrationGeometry.Carrier.WaveFlow.analytic_error
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.seed_jet
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.seed_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.profile_start
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.profile_time
#print axioms MigrationGeometry.Carrier.WaveFlow.Law.profile_smooth
