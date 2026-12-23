import Migration.Carrier.TimeFourier.PulseSpectrum

/-! # The fast Fourier estimates of (4.12) in C(Q) with Bochner inversion at every past time -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace TimeFourier

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Pulse Pulse.Fold
variable {ε N l t q : ℝ}

theorem mass_rem_smooth {G : Slow.Field} {K : Set ℝ} {β : ℝ → ℝ}
    (g : Slow.Small K ε G) (c : ContDiff ℝ ∞ β) (a : |l|≤ε) (n : 1≤N)
    (i : q∈K) (r : ℝ) :
    ContDiffAt ℝ ∞ (fun y => massRem β G l N⁻¹ y r (N*y)) q := by
  have u : ContDiffAt ℝ ∞ (fun y => (l,N⁻¹,y)) q :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have v : ContDiffAt ℝ ∞ (fun y => (l,(0:ℝ),y)) q :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  have m := Patch.inverse n
  have z : |(0:ℝ)|≤1 := by norm_num
  have p := g.smooth l a _ z _ i
  have o := (h_smooth p).comp q v
  have r₀ := (contDiffAt_const (c:=N⁻¹) (𝕜:=ℝ)).smul o
  have d := (((g.smooth l a _ m _ i).comp q u).sub (p.comp q v)).sub r₀
  change ContDiffAt ℝ ∞ (Slow.rem G l N⁻¹) q at d
  have j (s : ℕ) : ContDiff ℝ ∞ (fun y => WaveFlow.jet s (-r) (N*y)) :=
    (jet_operator_smooth s (-r)).comp (contDiff_const.mul contDiff_id)
  have b := g.massJet_smooth c
  have e (w : Waves) (x : ℝ) : deriv (val w r) x = WaveFlow.jet 1 (-r) x w :=
    (jet_deriv 0 _ _ _).deriv
  simp only [massRem,e]
  have m₁ := (j 1).contDiffAt.clm_apply d
  have m₂ := (j 0).contDiffAt.clm_apply ((b.smooth l a _ m _ i).comp q u)
  have m₃ := (j 0).contDiffAt.clm_apply ((b.smooth l a _ z _ i).comp q v)
  have m₄ := m₁.neg.sub ((contDiffAt_const (c:=N⁻¹)).mul (m₂.sub m₃))
  exact m₄

variable {S : Patch} {d : Slow.Field}

theorem mass_integral_cont (p : S.Positive d ε) (a : |l|≤ε) (n : 1≤N)
    (k : t≤0) (b : S.Side q) : ContinuousAt (S.massError d l N t) q := by
  obtain ⟨C,_,v⟩ := p.defect_bound
  have u : ContinuousAt (fun y => ∫ s in Iic t, S.defect d l N y s) q := by
    have j := zero_lt_one.trans_le n
    apply continuousAt_of_dominated (bound:=fun s => C * |l| * exp (N^2/2*s))
    · exact Eventually.of_forall fun y => (S.defect_cont d l N y).aestronglyMeasurable
    · filter_upwards [b.near] with y h
      filter_upwards [ae_restrict_mem measurableSet_Iic] with s hs
      rw [Real.norm_eq_abs]
      exact v l a N n y h s ((mem_Iic.mp hs).trans k)
    · exact (integrableOn_exp_mul_Iic (by positivity : 0<N^2/2) t).const_mul _
    · refine Eventually.of_forall fun s => ?_
      exact (continuousAt_const.mul (continuous_sin.continuousAt.pow 2)).mul
        (mass_rem_smooth p.toRatio.current_small S.run.b a n
          (interior_subset b.1) (N^2*s)).continuousAt
  apply u.neg.congr_of_eventuallyEq
  exact b.near.mono fun _ h => p.mass_error_eq a n h k

end

/-! ## Continuity and parity of both physical errors, including the switch -/

section
open WaveFlow WaveFlow.Slow WaveFlow.Slow.Diagonal Pulse Pulse.Fold
variable {ε N l t q : ℝ}
variable (F : Family)

theorem height_smooth (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) :
    ContDiff ℝ ∞ (F.heightError l N t) := by
  apply F.glue _ (fun _ i => (F.absent_errors i _ _ _).1)
  intro q b
  have h := sample_smooth (F.good.toRatio.vertical_small.smooth _ a _ (Patch.inverse n) _
    (interior_subset b.2.1)) (N^2*t)
  have c := ((contDiffAt_const (c:=N)).mul contDiff_sin.contDiffAt).mul h
  apply (c.comp q (Pulse.Fold.smooth b.1)).congr_of_eventuallyEq
  filter_upwards [F.near b] with x i
  rw [F.height_error_eq a n k i,F.S.closed_height_eq _ (a.trans F.good.le) n i.2 k]
  rfl

theorem mass_cont (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) :
    Continuous (F.massError l N t) := by
  apply continuous_iff_continuousAt.mpr
  intro q
  by_cases i : angle q∈F.A.K
  · have b := F.chart_of_mem i
    have h := mass_integral_cont F.good.toPositive a n k b.2
    apply (h.comp Pulse.Fold.angle_cont.continuousAt).congr_of_eventuallyEq
    exact (F.near b).mono fun _ u => F.mass_error_eq a n k u
  · exact (continuousAt_const (y:=(0:ℝ))).congr_of_eventuallyEq
      ((F.A.absent i).mono fun _ u => (F.absent_errors u _ _ _).2)

theorem residual_symmetries (a : |l|≤F.ε) (n : 1≤N) (k : t≤0) :
    Symmetry (F.heightError l N t) ∧ Symmetry (F.massError l N t) := by
  have i (x y : ℝ) (h : angle y = angle x) :
      F.heightError l N t y = F.heightError l N t x ∧
      F.massError l N t y = F.massError l N t x := by
    by_cases b : angle x ∈ F.A.K
    · have d := F.chart_of_mem b
      have e := F.chart_of_mem (q:=y) (h.symm ▸ b)
      rw [F.height_error_eq a n k d,F.height_error_eq a n k e,
        F.mass_error_eq a n k d,F.mass_error_eq a n k e,h]
      exact ⟨rfl,rfl⟩
    · have u := F.absent_errors b l N t
      have v := F.absent_errors (q:=y) (h.symm ▸ b) l N t
      exact ⟨v.1.trans u.1.symm,v.2.trans u.2.symm⟩
  exact ⟨fun q => ⟨(i _ _ (Fold.even q)).1,(i _ _ (Fold.mirror q)).1⟩,
    fun q => ⟨(i _ _ (Fold.even q)).2,(i _ _ (Fold.mirror q)).2⟩⟩

end

/-! ## Bochner integrable time densities with values in continuous functions on the angular interval -/

section
open Pulse
variable {ε α N l t : ℝ} {f : Profile} {w : ℝ → ℝ} {k : ℕ}

abbrev Window := Icc (-(π/2)) (π/2)
abbrev ArcValue := C(↥Window,ℂ)

def synthesis (U : ℝ → ArcValue) (t : ℝ) : ArcValue :=
  ((2*π:ℝ):ℂ)⁻¹ • ∫ ξ, kernel (-t) ξ • U ξ

theorem synthesis_apply {U : ℝ → ArcValue} (h : Integrable U) (t : ℝ) (q : ↥Window) :
    synthesis U t q = inverse (fun ξ => U ξ q) t := by
  have s : Continuous (kernel (-t)) := by unfold kernel; fun_prop
  have i : Integrable (fun ξ => kernel (-t) ξ • U ξ) := by
    apply h.norm.mono' (s.aestronglyMeasurable.smul h.aestronglyMeasurable)
    exact Eventually.of_forall fun ξ => by simp [norm_smul,kernel_norm]
  rw [synthesis,ContinuousMap.smul_apply,ContinuousMap.integral_apply i,inverse]
  rfl

/-- The actual Bochner density on Q. -/
def OnWindow (k ℓ : ℕ) (α N A : ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  ∃ U : C(ℝ,ArcValue), Integrable U ∧
    (∀ ξ, ‖U ξ‖ ≤ A * (μ ξ ^ ℓ * envelope k N ξ)) ∧
    ∀ t : ℝ, t≤0 → ∀ q : ↥Window, synthesis U t q = ↑(damp α t * g t q)

def ArcEstimate (ε : ℝ) (k ℓ : ℕ) (v : ℝ → ℝ) (f : Profile) : Prop :=
  ∃ B : ℝ, 0<B ∧ ∀ α ∈ Icc (0:ℝ) (1/2), ∀ l : ℝ, |l|≤ε/2 → ∀ N : ℝ, 2≤N →
    OnWindow k ℓ α N (B * |l| * v N) (f l N)

theorem as_window (U : ℝ → ℝ → ℂ) (d : Continuous (fun z : ℝ × ℝ => U z.2 z.1)) :
    ∃ W : C(ℝ,ArcValue), ∀ ξ (q : ↥Window), W ξ q = U q ξ := by
  have v : Continuous (fun z : ℝ × ↥Window => (z.1,(z.2:ℝ))) :=
    continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
  let W : C(ℝ × ↥Window,ℂ) := ⟨_,d.comp v⟩
  exact ⟨W.curry,fun _ _ => rfl⟩

theorem arc_integrable {U : C(ℝ,ArcValue)} {A : ℝ} (e : 1≤k) (n : 2≤N) (a : 0≤A)
    (h : ∀ ξ q, ‖U ξ q‖ ≤ A * envelope k N ξ) : Integrable U := by
  apply ((envelope_integrable n e).const_mul A).mono' U.continuous.aestronglyMeasurable
  exact Eventually.of_forall fun ξ =>
    ((U ξ).norm_le (mul_nonneg a (envelope_pos k N ξ).le)).mpr (h ξ)

theorem transfer {v : ℝ → ℝ} {ℓ : ℕ} (h : Fast ε w f) (e : 1≤k)
    (g : Estimate ε k ℓ v f)
    (s : ∀ l : ℝ, |l|≤ε/2 → ∀ N : ℝ, 2≤N → ∀ t : ℝ, t≤0 → Continuous (f l N t)) :
    ArcEstimate ε k ℓ v f := by
  obtain ⟨B,p,z⟩ := g
  obtain ⟨C,c,u⟩ := uniform h
  refine ⟨B,p,fun α a l b N n => ?_⟩
  have d := data_continuous h a b n (s l b N n) k
  obtain ⟨U,hu⟩ := as_window (data k α f l N) d
  have w₀ : 0 ≤ |l| * w N := (u l b N n 0).nonneg
  have i : Integrable U := by
    apply arc_integrable e n (mul_nonneg (constant_pos c k).le w₀)
    intro ξ q
    rw [hu]
    exact ((u l b N n q).spectral a n k ξ).1
  obtain ⟨r,y⟩ := z α a l b N n
  refine ⟨U,i,fun ξ => ?_,fun t ht q => ?_⟩
  · apply ((U ξ).norm_le ((norm_nonneg _).trans (y 0 ξ))).mpr
    intro q
    rw [hu]
    exact y q ξ
  · rw [synthesis_apply i]
    simp only [hu]
    exact (r q).2.2 t ht

end

/-! ## All time Fourier estimates in the continuous-function space of (4.12) -/

section
open Pulse
variable {ε α N l t : ℝ} {f : Profile} {w : ℝ → ℝ} {k : ℕ}

/-- Each estimate is in the Banach space C(Q), including absolute convergence in that space. -/
structure WindowEstimates (F : Family) (k : ℕ) : Prop where
  height : ArcEstimate F.ε k 0 (fun N => N⁻¹) F.y
  slope : ArcEstimate F.ε k 0 (fun _ => 1) F.z
  strain : ArcEstimate F.ε k 0 (fun _ => 1) F.B
  density : ArcEstimate F.ε k 0 (fun _ => 1) F.V
  metric : ArcEstimate F.ε k 0 (fun _ => 1) (fun l N t q => F.D l N t q - 1)
  slope_derivative : ArcEstimate F.ε k 1 (fun _ => 1) F.zq
  current : ArcEstimate F.ε k 1 (fun _ => 1) F.I
  height_error : ArcEstimate F.ε k 1 (fun N => N⁻¹^2) F.heightError
  mass_error : ArcEstimate F.ε k 0 (fun N => N⁻¹^2) F.massError

theorem on_window (F : Family) (e : 1≤k) : WindowEstimates F k := by
  have u := pulse_estimates F e
  have g {l : ℝ} (a : |l|≤F.ε/2) : |l|≤F.ε := a.trans (half_le_self F.good.pos.le)
  have m {N : ℝ} (n : 2≤N) : 1≤N := by linarith
  refine ⟨transfer F.fast_y e u.height ?_,transfer F.fast_z e u.slope ?_,
    transfer F.fast_B e u.strain ?_,transfer F.fast_V e u.density ?_,
    transfer F.fast_D e u.metric ?_,transfer F.fast_zq e u.slope_derivative ?_,
    transfer F.fast_I e u.current ?_,transfer F.fast_E e u.height_error ?_,
    transfer F.fast_P e u.mass_error ?_⟩ <;> intro l a N n t b
  · exact (F.y_smooth (g a) (m n) t).continuous
  · exact (F.z_smooth (g a) (m n) t).continuous
  · exact (F.B_smooth (g a) (m n) b).continuous
  · exact (F.V_smooth (g a) (m n) t).continuous
  · exact (continuous_const.add (continuous_const.mul
      (F.B_smooth (g a) (m n) b).continuous)).sqrt.sub continuous_const
  · exact (contDiff_infty_iff_deriv.mp (F.z_smooth (g a) (m n) t)).2.continuous
  · exact (F.I_smooth (g a) (m n) b).continuous
  · exact (height_smooth F (g a) (m n) b).continuous
  · exact mass_cont F (g a) (m n) b

end

end TimeFourier

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.TimeFourier.mass_rem_smooth
#print axioms MigrationGeometry.Carrier.TimeFourier.mass_integral_cont
#print axioms MigrationGeometry.Carrier.TimeFourier.mass_cont
#print axioms MigrationGeometry.Carrier.TimeFourier.height_smooth
#print axioms MigrationGeometry.Carrier.TimeFourier.residual_symmetries
#print axioms MigrationGeometry.Carrier.TimeFourier.synthesis_apply
#print axioms MigrationGeometry.Carrier.TimeFourier.transfer
#print axioms MigrationGeometry.Carrier.TimeFourier.on_window
