import Migration.Carrier.ChartRegularity.InteriorWindow

/-! # A finite differentiability starting point for the actual interior phase -/

noncomputable section
open Set Filter MeasureTheory Real
open scoped Topology ContDiff ComplexConjugate
namespace MigrationGeometry.Carrier
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
namespace ChartRegularity

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}
open MaterialPhase ProfileConstruction
variable {v : Correction.Path} {Φ : Correction.Fields} {f : Pulse.Family}
variable {W : Coefficient} {g : ℝ → ℝ}

/-- We retain a full-line extension to avoid any convention for a one-sided
derivative. Only its restriction to the closed past is fixed. -/
def PastTime (j : ℕ) (F : Field) :=
  ∃ G, TimeClass j G ∧ ∀ t≤0, ∀ q, F t q=G t q

namespace PastTime

theorem of_class (h : TimeClass j F) : PastTime j F :=
  ⟨F,h,fun _ _ _ => rfl⟩

theorem congr (h : PastTime j F) (e : ∀ t≤0, ∀ q, F t q=G t q) : PastTime j G := by
  obtain ⟨f,u,b⟩ := h
  exact ⟨f,u,fun t a q => (e _ a q).symm.trans (b _ a q)⟩

theorem mono (h : PastTime j F) (u : ℓ≤j) : PastTime ℓ F := by
  obtain ⟨f,a,c⟩ := h
  exact ⟨f,a.mono u,c⟩

theorem closed (h : PastTime j F) : Closed F := by
  obtain ⟨f,a,c⟩ := h
  exact (Continuous.continuousOn a.cont).congr (fun x b => c x.1 b.1 x.2)

theorem add (h : PastTime j F) (d : PastTime j G) : PastTime j (F+G) := by
  obtain ⟨f,u,e⟩ := h
  obtain ⟨g,v,r⟩ := d
  exact ⟨_,u.add v,fun t a q => congrArg₂ (·+·) (e _ a q) (r _ a q)⟩

theorem mul (h : PastTime j F) (d : PastTime j G) : PastTime j (F*G) := by
  obtain ⟨f,u,e⟩ := h
  obtain ⟨g,v,r⟩ := d
  exact ⟨_,u.mul v,fun t a q => congrArg₂ (·*·) (e _ a q) (r _ a q)⟩

theorem neg (h : PastTime j F) : PastTime j (-F) := by
  obtain ⟨f,u,e⟩ := h
  exact ⟨_,u.neg,fun t a q => congrArg Neg.neg (e _ a q)⟩

theorem shifted (h : TimeClass j F) :
    PastTime j (fun t q => Correction.scale t*F t q) :=
  of_class ((time_tick (d:=Correction.scale) (by unfold Correction.scale; fun_prop)).mul h)

theorem deriv (h : PastTime (j+1) F) (u : t<0) (q : ℝ) :
    HasDerivAt (fun v => F v q) (timeD F t q) t := by
  obtain ⟨f,a,b⟩ := h
  have c := (a.deriv t q).congr_of_eventuallyEq (f₁:=fun v => F v q)
    ((eventually_lt_nhds u).mono fun _ w => b _ w.le q)
  exact c.differentiableAt.hasDerivAt

theorem diff (h : PastTime (j+1) F) : ∃ G, TimeClass j G ∧ ∀ t<0, ∀ q, timeD F t q=G t q := by
  obtain ⟨f,a,b⟩ := h
  refine ⟨_,a.step,fun t u q => ?_⟩
  exact ((a.deriv t q).congr_of_eventuallyEq (f₁:=fun v => F v q)
    ((eventually_lt_nhds u).mono fun _ w => b _ w.le q)).deriv

end PastTime

theorem fixed_jets (r : j+2≤k) (l : ℓ≤2) (h : Fixed k ℓ a W) :
    ∀ᶠ N in atTop, ∀ m : SlowHeat.Band, m.m=count N → TimeClass j (W N m) := by
  obtain ⟨_,_,u⟩ := h
  filter_upwards [eventually_ge_atTop 2,u] with N n g m e
  exact time_class n r l (g m e)

end

/-! ## Joint time regularity of the physical pulse and all three heat inputs -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}
open MaterialPhase ProfileConstruction
variable {v : Correction.Path} {Φ : Correction.Fields} {f : Pulse.Family}
variable {W : Coefficient} {g : ℝ → ℝ}

theorem time_stationary (κ N : ℝ) (m : SlowHeat.Band) (d : Continuous g) (j : ℕ) :
    TimeClass j ((standing κ * spatial g) N m) :=
  time_space (continuous_const.mul d) j

structure InitialTime (j : ℕ) (A : Correction.Setup) : Prop where
  y : PastTime j (fun t q => (A.input t q).y)
  z : PastTime j (fun t q => (A.input t q).z)
  zq : PastTime j (fun t q => (A.input t q).zq)
  b : PastTime j (fun t q => (A.input t q).b)
  I : PastTime j (fun t q => (A.input t q).I)
  w : PastTime j (fun t q => (A.input t q).w)
  L : PastTime j (fun t q => (A.input t q).L)
  Lq : PastTime j (fun t q => (A.input t q).Lq)

theorem pulse_jet {u : Pulse.Profile} (m : SlowHeat.Band)
    (h : TimeClass j (fast k A.κ 0 u A.N m)) :
    PastTime j (u A.l A.N) :=
  ⟨_,h,fun _ b q => (plain A.window.pos b k A.κ u m q).symm⟩

theorem initial_time [hk : Fact (2≤k)] (f : Pulse.Family) (z : Regime k J κ) (r : j+2≤k) :
    ∀ᶠ N in atTop, ∀ A : Correction.Setup, A.F=f → A.N=N → A.κ=κ → A.J=J →
      A.S.m=count N → InitialTime j A := by
  have d := pulse_bounds f z zero_mem
  have a := even_height f z zero_mem
  have b := even_slope f z zero_mem
  have c := even_bend f z zero_mem
  have l := odd_value z zero_mem
  have u := odd_slope z zero_mem
  have v := odd_bend z zero_mem
  rw [damped_zero] at a b c l u v
  filter_upwards [fixed_jets r (by decide) d.height,fixed_jets r (by decide) d.slope,
    fixed_jets r (by decide) d.bend,fixed_jets r (by decide) d.density,
    fixed_jets r (by decide) d.current,fixed_jets r (by decide) a,
    fixed_jets r (by decide) b,fixed_jets r (by decide) c,
    fixed_jets r (by decide) l,fixed_jets r (by decide) u,fixed_jets r (by decide) v]
    with N y p q s t x w h Y P Q A i e m g o
  subst f N κ J
  have B := time_stationary A.κ A.N A.S continuous_sin j
  have C := time_stationary A.κ A.N A.S continuous_cos j
  refine ⟨pulse_jet (A:=A) A.S (y A.S o),pulse_jet (A:=A) A.S (p A.S o),
    pulse_jet (A:=A) A.S (q A.S o),pulse_jet (A:=A) A.S (s A.S o),
    pulse_jet (A:=A) A.S (t A.S o),?_,?_,?_⟩
  · refine ⟨_,(x A.S o).add ((Y A.S o).add B),fun t d q => ?_⟩
    simp only [Pi.add_apply,Pi.sub_apply,sub_add_cancel,(odd_past A d q).1]
    rfl
  · refine ⟨_,(w A.S o).add ((P A.S o).add C),fun t d q => ?_⟩
    simp only [Pi.add_apply,Pi.sub_apply,sub_add_cancel,(odd_past A d q).2.1]
    rfl
  · refine ⟨_,(h A.S o).add ((Q A.S o).add B.neg),fun t d q => ?_⟩
    simp only [Pi.add_apply,add_neg_cancel_right,(odd_past A d q).2.2]
    rfl

end

/-! ## Temporal derivatives of the actual chart, including flux and divided strain -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}
open MaterialPhase ProfileConstruction
variable {v : Correction.Path} {Φ : Correction.Fields} {f : Pulse.Family}
variable {W : Coefficient} {g : ℝ → ℝ}

structure TimeChart (j : ℕ) (Φ : Correction.Fields) : Prop where
  y : PastTime j Φ.y
  z : PastTime j Φ.z
  zq : PastTime j Φ.zq
  b : PastTime j Φ.b
  a : PastTime j (fun t _ => Φ.a t)
  r : PastTime j Φ.r
  I : PastTime j Φ.I

theorem TimeChart.closed (h : TimeChart j Φ) : ClosedChart Φ :=
  ⟨⟨h.y.closed,h.z.closed,h.zq.closed⟩,h.b.closed,h.a.closed,h.r.closed,h.I.closed⟩

theorem chart_time (h : InitialTime j A) (w : TimePath j v) :
    TimeChart j (Correction.total A v) := by
  have c : TimeClass j (fun t _ => (v t 0).A) := by
    have u (i : ℕ) : timeD^[i] (fun t _ => (v t 0).A) =
        (fun t _ => timeD^[i] (fun t q => (v t q).A) t 0) := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply' timeD i
          (fun t q => (v t q).A),ih]; rfl
    intro i r
    rw [u,u]
    have l := w.turn i r
    exact ⟨Continuous.comp l.1 (continuous_fst.prodMk continuous_const),
      fun s t _ => l.2 s t 0⟩
  refine ⟨(h.y.add h.w).add (PastTime.shifted w.height),
    (h.z.add h.L).add (PastTime.shifted w.slope),
    (h.zq.add h.Lq).add (PastTime.shifted w.bend),
    h.b.add (PastTime.shifted w.strain),PastTime.shifted c,?_,
    h.I.add (PastTime.shifted w.current)⟩
  obtain ⟨H⟩ := cutoff_exists A.F
  have l : PastTime j (fun t q => (A.input t q).b / sin q) := by
    refine (h.b.mul (PastTime.of_class (time_space H.cont _))).congr ?_
    intro t _ q
    change A.F.B A.l A.N t q * H.val q = A.F.B A.l A.N t q / sin q
    by_cases b : Pulse.Fold.angle q ∈ A.F.A.K
    · rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right (H.pulse _ b)]
    rw [A.F.absent_B b,zero_div,zero_mul]
  exact l.add (PastTime.shifted w.quotient)

structure Seed (Φ : Correction.Fields) : Prop extends Chart.Sound Φ where
  time : TimeChart 2 Φ
  periodic : ∀ t≤0, Function.Periodic (Φ.b t) (2*π)

theorem seed (h : InitialTime 2 A) (w : Prepared 2 A s) :
    Seed (Correction.total A (path s)) :=
  ⟨sound w.real,chart_time h w.regular,fun _ _ => strain_period A s⟩

end

/-! ## Two time derivatives on the same solution that attains the switch -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}
open MaterialPhase ProfileConstruction
variable {v : Correction.Path} {Φ : Correction.Fields} {f : Pulse.Family}
variable {W : Coefficient} {g : ℝ → ℝ}

theorem constructed (f : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, Even n →
      ∃ A : Correction.Setup, A.F=f ∧ A.N=n ∧ A.κ=κ ∧ A.S.m=count n ∧
      ∃ s, Prepared 2 A s ∧ Seed (Correction.total A (path s)) ∧
        ∀ᶠ τ in 𝓝[<] (0:ℝ), ∃ G, Correction.Target f A.S n κ
          ((Correction.total A (path s)).y τ) G := by
  let _ : Fact (2≤(4:ℕ)) := ⟨by decide⟩
  have z : Regime 4 59 κ := ⟨by decide,a,a.le,b⟩
  obtain ⟨H⟩ := cutoff_exists f
  have u : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [near_switch H z,u.eventually (initial_time f z (by decide : 2+2≤4))]
    with n h t e
  obtain ⟨A,g,r,m,l,d,_,s,w,y⟩ := h e
  exact ⟨A,g,r,m,d,s,w,seed (t A g r m l d) w,y⟩

theorem switch_with_jets (f : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ S : SlowHeat.Band, S.m=count n ∧
      ∃ Φ : Correction.Fields, Seed Φ ∧ Pinned Φ ∧
        (∀ t≤0, EvenHeat.Background.Embedded (Φ.y t) (base n κ)) ∧
        ∀ᶠ τ in 𝓝[<] (0:ℝ), ∃ G, Correction.Target f S n κ (Φ.y τ) G := by
  filter_upwards [constructed f a b] with n c e
  obtain ⟨A,_,r,u,d,s,w,y,z⟩ := c e
  refine ⟨A.S,d,_,y,correction_pin A w.size.bounded,?_,z⟩
  intro t l
  have j := w.real.safe.embedded w.real.solves l
  rwa [Correction.Setup.e,r,u] at j

end

end ChartRegularity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRegularity.PastTime.closed
#print axioms MigrationGeometry.Carrier.ChartRegularity.PastTime.diff
#print axioms MigrationGeometry.Carrier.ChartRegularity.PastTime.deriv
#print axioms MigrationGeometry.Carrier.ChartRegularity.fixed_jets
#print axioms MigrationGeometry.Carrier.ChartRegularity.initial_time
#print axioms MigrationGeometry.Carrier.ChartRegularity.pulse_jet
#print axioms MigrationGeometry.Carrier.ChartRegularity.TimeChart.closed
#print axioms MigrationGeometry.Carrier.ChartRegularity.chart_time
#print axioms MigrationGeometry.Carrier.ChartRegularity.seed
#print axioms MigrationGeometry.Carrier.ChartRegularity.constructed
#print axioms MigrationGeometry.Carrier.ChartRegularity.switch_with_jets
