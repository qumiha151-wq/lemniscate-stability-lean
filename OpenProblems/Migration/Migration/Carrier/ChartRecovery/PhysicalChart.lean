import Migration.Carrier.ChartRecovery.PhysicalLoads

/-! # The embedded chart and the terminal error on the closed past -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ChartRecovery

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}
open TimeSynthesis (Equation bare)
variable {d : ℝ → ℝ} {G L P : Field}

theorem height_rate (h : Equation d s (realCast G) (realCast L) (realCast P)) (t q : ℝ) :
    HasDerivAt (fun u => (path s u q).Y)
      (2*d t*(path s t q).r+G t q-(path s t q).Yqq-3/2*(path s t q).Y) t := by
  apply (real_derivative (h.first t q)).congr_deriv
  rw [TimeSynthesis.fixed_g]
  simp only [realCast,path,Complex.sub_re,Complex.add_re,Complex.ofReal_re,
    ← Complex.ofReal_ofNat,← Complex.ofReal_one,← Complex.ofReal_div,← Complex.ofReal_mul,Complex.re_ofReal_mul]
  ring

theorem middle_rate (h : Equation d s (realCast G) (realCast L) (realCast P)) (t q : ℝ) :
    metric (d t) q * (((s t).val .bq q).re+2*(cos q*(path s t q).r)) =
      (path s t q).U+L t q := by
  have i := congrArg Complex.re (h.middle t q)
  rw [← real_mass] at i
  simp only [Density.co,realCast,Complex.add_re,Complex.ofReal_re,←Complex.ofReal_ofNat,
    Complex.re_ofReal_mul] at i
  exact i

theorem middle_derivative (h : Equation d s (realCast G) (realCast L) (realCast P))
    (a : 0<d t) (q : ℝ) :
    HasDerivAt (fun y => sin y^2*((path s t y).B-(path s t y).A))
      (sin q^2 / metric (d t) q * ((path s t q).U+L t q)) q := by
  apply (((hasDerivAt_sin q).pow 2).mul ((density_q s t q).sub_const (path s t 0).A)).congr_deriv
  rw [← middle_rate h t q,← mul_assoc,div_mul_cancel₀ _ (metric_pos a q).ne',
    show (path s t 0).A=(path s t q).A from rfl,density_trace]
  norm_num
  ring

def shifted (d : ℝ → ℝ) (s : ℝ → State) (P : Field) (t q : ℝ) :=
  metric (d t) q*(path s t q).B+2*(d t*(cos q*(path s t q).Yq))+P t q

theorem shifted_read (d : ℝ → ℝ) (s : ℝ → State) (P : Field) (t q : ℝ) :
    (bare (d t) (s t) q+realCast P t q).re = shifted d s P t q := by
  rw [bare,← real_mass]
  simp only [shifted,Density.co,path,realCast,Complex.add_re,Complex.ofReal_re,
    ←Complex.ofReal_ofNat,Complex.re_ofReal_mul]

theorem mass_rate (h : Equation d s (realCast G) (realCast L) (realCast P)) (t q : ℝ) :
    HasDerivAt (fun u => shifted d s P u q)
      (deriv (fun y => (path s t y).U) q - shifted d s P t q/2) t := by
  have i := real_derivative (h.last t q)
  dsimp only at i
  rw [(current_q s t q).deriv]
  simp only [Complex.sub_re,←Complex.ofReal_ofNat,←Complex.ofReal_one,←Complex.ofReal_div,
    Complex.re_ofReal_mul,shifted_read] at i
  exact i.congr_deriv (by ring)

end

/-! ## Return to the original chart laws, including the one-sided derivative at zero -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}
open TimeSynthesis (Equation bare)
variable {d : ℝ → ℝ} {G L P : Field}

theorem shifted_eq (h : Agrees A s t q G L P) (w : d t=A.d t) :
    shifted d s P t q=Correction.shiftedMass A (path s) t q := by
  rw [shifted,w,h.mass,Correction.shiftedMass,Site.linear]
  change (A.input t q).M * (path s t q).B +
    2*(A.d t*(cos q*(path s t q).Yq)) + _ =
    (A.input t q).M * (path s t q).B + 2*A.d t*cos q*(path s t q).Yq + _
  ring

theorem physical_rows (h : Equation d s (realCast G) (realCast L) (realCast P))
    (w : ∀ t≤0, d t=A.d t)
    (b : ∀ t≤0, ∀ q, Agrees A s t q G L P) : Correction.Solves A (path s) := by
  refine ⟨fun _ _ _ => rfl,fun t _ => density_trace s t,fun t _ => height_q s t,
    fun t _ => slope_q s t,?_,?_,fun t _ q => (current_q s t q).differentiableAt,?_⟩
  · intro t i q
    have z := height_rate h t q
    rw [w t i,(b t i q).height] at z
    exact z.hasDerivWithinAt
  · intro t i q
    have y : 0<d t := by rw [w t i]; exact A.thickness_pos _
    have z := middle_derivative h y q
    rw [w t i,(b t i q).flux] at z
    exact z
  intro t i q
  have z := mass_rate h t q
  rw [shifted_eq (b t i q) (w t i)] at z
  exact z.hasDerivWithinAt.congr (fun y j => (shifted_eq (b y j q) (w y j)).symm)
    (shifted_eq (b t i q) (w t i)).symm

theorem solves (e : Extension A p) (h : Solved k A.J A.κ A.N A.S p x s) :
    Correction.Solves A (path s) :=
  physical_rows h.equation (fun _ i => past_depth A i 0) (fun _ i => agree e h i)

theorem exact_chart (e : Extension A p) (h : Solved k A.J A.κ A.N A.S p x s) :
    (Correction.total A (path s)).Laws := (solves e h).exact_chart

end

/-! ## The second derivative gains at most one factor of N on time evaluation -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

open TimeFourier TimeAlgebra

theorem slope_envelope (n : 2≤N) (k : ℕ) (ξ : ℝ) :
    weight 1 (k+1) N ξ ≤ N*envelope k N ξ := by
  have p := zero_lt_two.trans_le n
  have v := scale_pos N ξ
  have j : μ ξ≤N*scale N ξ := by
    have e : N^2*scale N ξ=N^2+|ξ| := by rw [scale,mul_add,mul_one,mul_div_cancel₀ _ (by positivity)]
    have m := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right v.le (scale_ge N ξ))
      (sq_nonneg N)
    have h : (μ ξ)^2 ≤ (N*scale N ξ)^2 := by
      rw [μ_sq,mul_pow,sq (scale N ξ)]
      nlinarith
    exact le_of_sq_le_sq h (by positivity)
  rw [weight,pow_one,envelope,envelope,pow_succ]
  field_simp
  exact j.trans_eq (mul_comm _ _)

theorem high_trace {F : Field} {C : ℝ} [v : Valid k N] (h : Size k N 1 C F) (t q : ℝ) :
    |F t q| ≤ N*(C*(8*log N)) := by
  have p := h.pos
  have n := zero_lt_two.trans_le v.n
  obtain ⟨U,r,g⟩ := h
  have a := v.a
  have i : 1≤k-1 := by omega
  rw [← Real.norm_eq_abs,← Complex.norm_real,← r.time,inverse,norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ?_
  · rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact inv_le_one_of_one_le₀ (by linarith [pi_gt_three])
  refine (norm_integral_le_of_norm_le ((envelope_integrable v.n i).const_mul (C*N)) ?_).trans ?_
  · refine Eventually.of_forall fun ξ => ?_
    rw [norm_mul,kernel_norm,one_mul,mul_assoc]
    apply (g ξ q).trans
    have u := slope_envelope v.n (k-1) ξ
    rw [Nat.sub_add_cancel (by omega : 1≤k)] at u
    exact mul_le_mul_of_nonneg_left u p
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (TimeAlgebra.mass v.n i) (mul_nonneg p n.le)).trans_eq (by ring)

end

/-! ## The solution satisfies the chart's weighted estimates with explicit constants -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

theorem low_trace (A : Setup) (i : ‖x‖≤RegularCorrection.radius A.N A.κ) :
    ‖x‖*(8*log A.N) ≤ Correction.low 8 1 A.N A.κ := by
  have n := log_nonneg A.large
  have e : RegularCorrection.radius A.N A.κ=Correction.radius A.N A.κ :=
    (RegularCorrection.ball_formula A.window.pos _).trans (Correction.radius_form A.window.pos _).1.symm
  rw [e] at i
  rw [Correction.low,Correction.loss,pow_one,mul_comm _ (Correction.radius _ _)]
  exact mul_le_mul i (by linarith) (by positivity) ((norm_nonneg _).trans i)

theorem past_coordinates (h : Solved k A.J A.κ A.N A.S p x s) (b : t≤0) (q : ℝ) :
    Coordinates (A.d t) (R (A.d t) q) (pieces k A.N x t q) (path s t q) := by
  have g := coordinates h.records t q
  have i : SlowHeat.Parameters.thickness A.S A.J A.N A.κ t=A.d t := past_depth A b q
  rwa [i] at g

variable [hk : Fact (2≤k)]

theorem weighted (h : Solved k A.J A.κ A.N A.S p x s) : Correction.Weighted A (path s) 8 1 := by
  let _ : Valid k A.N := ⟨A.window.large,hk.out⟩
  refine ⟨fun t _ => slot_period s t .y,fun t b q => ?_,fun t b q => ?_⟩
  · have y : Size k A.N 0 ‖x‖ (field k A.N .slope x) := field_size _ _
    rw [← (past_coordinates h b q).slope]
    exact (y.eval t q).trans (low_trace A h.small)
  have y : Size k A.N 0 ‖x‖ (field k A.N .density x) := field_size _ _
  have e : 0<R (A.d t) q := TimeSynthesis.radius_positive (A.thickness_pos t) q
  change R (A.d t) q*|(path s t q).B|≤_
  calc
    _ = |pieces k A.N x t q .density| := by
      rw [(past_coordinates h b q).density,abs_mul,abs_of_pos e]
    _ ≤ _ := (y.eval t q).trans (low_trace A h.small)

theorem height_bound (h : Solved k A.J A.κ A.N A.S p x s) (t q : ℝ) :
    |(path s t q).Y| ≤ Correction.low 8 1 A.N A.κ := by
  let _ : Valid k A.N := ⟨A.window.large,hk.out⟩
  have y : Size k A.N 0 ‖x‖ (field k A.N .height x) := field_size _ _
  rw [← (coordinates h.records t q).height]
  exact (y.eval t q).trans (low_trace A h.small)

theorem bend_bound (h : Solved k A.J A.κ A.N A.S p x s) (b : t≤0) (q : ℝ) :
    |(path s t q).Yqq| ≤ Correction.high 8 1 A.N A.κ := by
  let _ : Valid k A.N := ⟨A.window.large,hk.out⟩
  have i : Size k A.N 0 ‖x‖ (field k A.N (.second false) x) := field_size _ _
  have j : Size k A.N 1 ‖x‖ (field k A.N (.second true) x) := field_size _ _
  have e : A.e≤R (A.d t) q :=
    (A.S.d_lower (SlowHeat.Parameters.peak_pos A.window.pos).le A.e t).trans (MovingDensity.Rge _ _)
  have w := low_trace A h.small
  rw [← (past_coordinates h b q).second,Correction.high,add_mul,add_comm (A.N*_)]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul,abs_inv,abs_of_pos ((Correction.e_pos A).trans_le e)]
    exact mul_le_mul (inv_anti₀ (Correction.e_pos A) e)
      ((i.eval t q).trans w) (abs_nonneg _) (inv_nonneg.mpr (Correction.e_pos A).le)
  exact (high_trace j t q).trans (mul_le_mul_of_nonneg_left w A.window.pos.le)

end

/-! ## Simultaneous value, slope and curvature bounds for any past slice -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

theorem slope_identity (s : ℝ → State) (t : ℝ) :
    deriv (fun q => (path s t q).Y) = fun q => (path s t q).Yq :=
  funext fun q => (height_q s t q).deriv

theorem bend_identity (s : ℝ → State) (t : ℝ) :
    deriv (fun q => (path s t q).Yq) = fun q => (path s t q).Yqq :=
  funext fun q => (slope_q s t q).deriv

theorem twice (s : ℝ → State) (t : ℝ) : ContDiff ℝ 2 (fun q => (path s t q).Y) := by
  apply (contDiff_succ_iff_deriv (n:=1)).mpr
  refine ⟨fun q => (height_q s t q).differentiableAt,by simp,?_⟩
  rw [slope_identity,contDiff_one_iff_deriv]
  refine ⟨fun q => (slope_q s t q).differentiableAt,?_⟩
  rw [bend_identity]
  exact Complex.continuous_re.comp ((s t).val .zq).continuous

theorem slice_errors [hk : Fact (2≤k)] (h : Solved k A.J A.κ A.N A.S p x s) (b : t≤0) :
    Correction.Errors (fun q => (path s t q).Y) 8 1 A.N A.κ := by
  refine ⟨twice _ _,fun j i q => ?_⟩
  interval_cases j
  · rw [iteratedDeriv_zero]
    exact height_bound h t q
  · rw [iteratedDeriv_one,slope_identity]
    exact (weighted h).slope t b q
  rw [iteratedDeriv_succ,iteratedDeriv_one,slope_identity,bend_identity]
  exact bend_bound h b q

end

/-! ## An embedded chart with quantitative terminal error under the profile hypotheses -/

section
open SpectralData FieldAlgebra CorrectionEstimates
open Correction (Site Step Path Setup)
open MovingDensity (State R Slot)
variable {N κ t q a b r : ℝ} {k J : ℕ}
variable {m : SlowHeat.Band} {x : Solution} {s : ℝ → State}
variable {p : Background} {A : Setup} {v : Step} {u : Site}

structure Realized (A : Setup) (s : ℝ → State) : Prop where
  solves : Correction.Solves A (path s)
  weighted : Correction.Weighted A (path s) 8 1
  safe : Correction.Safe A (path s)
  admissible : (Correction.total A (path s)).Admissible
  error : ∀ t≤0, Correction.Errors (fun q => (path s t q).Y) 8 1 A.N A.κ
  bounded : ∀ t q, |(path s t q).Y| ≤ Correction.low 8 1 A.N A.κ

variable [hk : Fact (2≤k)]

theorem realize (e : Extension A p) (h : Solved k A.J A.κ A.N A.S p x s)
    (b : ∀ v, Correction.Weighted A v 8 1 → Correction.Safe A v) :
    Realized A s :=
  let i := solves e h
  let u := weighted h
  let v := b _ u
  ⟨i,u,v,v.admissible i,fun _ => slice_errors h,height_bound h⟩

theorem embedded (F : Pulse.Family) (h : Regime k J κ) (w : ProfileBounds k J κ p)
    (e : p.EndEstimate k J κ) :
    ∀ᶠ N in atTop, (∃ m : SlowHeat.Band, m.m=SlowHeat.Parameters.count N) ∧
      ∀ A : Setup, A.F=F → A.N=N → A.κ=κ → A.J=J →
        A.S.m=SlowHeat.Parameters.count N → Extension A p → Reflected p N A.S →
        ∃ x s, Solved k J κ N A.S p x s ∧ Realized A s := by
  filter_upwards [solution h w e,Correction.weighted_safe F h.pos (by norm_num : (0:ℝ)≤8) 1]
    with N i b
  refine ⟨i.1,fun A f n u j g v r => ?_⟩
  obtain ⟨x,s,t⟩ := i.2 A.S g r
  have a : Solved k A.J A.κ A.N A.S p x s := by rwa [j,u,n]
  exact ⟨x,s,t,realize v a (b A f n u)⟩

/-- Matching is requested only at the physical scales of interest. In particular
it can be specialized to even natural N for the fast angular profile. -/
def Matched (F : Pulse.Family) (J : ℕ) (κ : ℝ) (p : Background) (N : ℝ) :=
  ∀ A : Setup, A.F=F → A.N=N → A.κ=κ → A.J=J → A.S.m=SlowHeat.Parameters.count N →
    Extension A p ∧ Reflected p N A.S

theorem exists_chart (F : Pulse.Family) (h : Regime k J κ) (w : ProfileBounds k J κ p)
    (e : p.EndEstimate k J κ) :
    ∀ᶠ N in atTop, Matched F J κ p N →
      ∃ A : Setup, A.F=F ∧ A.N=N ∧ A.κ=κ ∧ A.J=J ∧ A.S.m=SlowHeat.Parameters.count N ∧
        ∃ x s, Solved k J κ N A.S p x s ∧ Realized A s := by
  filter_upwards [embedded F h w e,EvenHeat.Background.eventually_window F h.pos h.range.2]
    with N i v a
  obtain ⟨m,u⟩ := i.1
  have r := h.order
  let A : Setup := ⟨F,m,N,κ,J,v,by omega⟩
  obtain ⟨b,c⟩ := a A rfl rfl rfl rfl u
  exact ⟨A,rfl,rfl,rfl,rfl,u,i.2 A rfl rfl rfl rfl u b c⟩

end

end ChartRecovery

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRecovery.height_rate
#print axioms MigrationGeometry.Carrier.ChartRecovery.middle_rate
#print axioms MigrationGeometry.Carrier.ChartRecovery.middle_derivative
#print axioms MigrationGeometry.Carrier.ChartRecovery.shifted_read
#print axioms MigrationGeometry.Carrier.ChartRecovery.mass_rate
#print axioms MigrationGeometry.Carrier.ChartRecovery.shifted_eq
#print axioms MigrationGeometry.Carrier.ChartRecovery.physical_rows
#print axioms MigrationGeometry.Carrier.ChartRecovery.solves
#print axioms MigrationGeometry.Carrier.ChartRecovery.exact_chart
#print axioms MigrationGeometry.Carrier.ChartRecovery.slope_envelope
#print axioms MigrationGeometry.Carrier.ChartRecovery.high_trace
#print axioms MigrationGeometry.Carrier.ChartRecovery.weighted
#print axioms MigrationGeometry.Carrier.ChartRecovery.height_bound
#print axioms MigrationGeometry.Carrier.ChartRecovery.bend_bound
#print axioms MigrationGeometry.Carrier.ChartRecovery.twice
#print axioms MigrationGeometry.Carrier.ChartRecovery.slice_errors
#print axioms MigrationGeometry.Carrier.ChartRecovery.realize
#print axioms MigrationGeometry.Carrier.ChartRecovery.embedded
#print axioms MigrationGeometry.Carrier.ChartRecovery.exists_chart
