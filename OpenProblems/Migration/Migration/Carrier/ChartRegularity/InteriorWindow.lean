import Migration.Carrier.ChartRegularity.TemporalJets
import Migration.Carrier.MaterialPhase.ClosedTraces

/-! # A switch interval for the actual chart, with terminal convergence through both turns -/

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

theorem trace (h : TimePath j v) : MaterialPhase.Trace v :=
  ⟨Continuous.continuousOn h.height.cont,Continuous.continuousOn h.slope.cont,
    Continuous.continuousOn h.bend.cont⟩

theorem closed (h : TimePath j v) (A : Correction.Setup) :
    ClosedJets (Correction.total A v) := (trace h).full A

theorem sound (y : Realized A s) : Chart.Sound (Correction.total A (path s)) :=
  Chart.from_solution y.solves y.safe (fun t _ => quotient_cont s t)

theorem rates [hk : Fact (2≤k)] (h : Solved k A.J A.κ A.N A.S p x s) :
    Rates A (path s) 8 1 :=
  ⟨ChartRecovery.weighted h,fun t _ q => ChartRecovery.height_bound h t q,
    ChartRecovery.bend_bound h le_rfl⟩

theorem terminal_limit (h : TimePath j (path s)) (y : Realized A s) {ε : ℝ} (z : 0<ε) :
    let X := Correction.total A (path s)
    ∀ᶠ t in 𝓝[<] (0:ℝ), ∀ i≤2, ∀ q, |iteratedDeriv i (X.y t-X.y 0) q|≤ε :=
  (sound y).two_limit (closed h A) z

theorem near_error (h : TimePath j (path s)) (y : Realized A s) :
    let X := Correction.total A (path s)
    ∀ᶠ t in 𝓝[<] (0:ℝ), Correction.Errors
      (endError (path s)+(X.y t-X.y 0)) 9 1 A.N A.κ := by
  have e : Correction.Errors (endError (path s)) 8 1 A.N A.κ := y.error 0 le_rfl
  filter_upwards [(sound y).errors_near (closed h A) A.large zero_lt_one 1 A.κ] with t w
  simpa only [show (8:ℝ)+1=9 by norm_num] using e.add w

end

/-! ## The same embedded solution hits the quantitative target throughout a left neighborhood -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}
open MaterialPhase ProfileConstruction
variable {v : Correction.Path} {Φ : Correction.Fields} {f : Pulse.Family}

structure Prepared (j : ℕ) (A : Correction.Setup) (s : ℝ → State) : Prop where
  real : Realized A s
  regular : TimePath j (path s)
  size : Rates A (path s) 8 1

theorem prepared [hk : Fact (2≤k)] (H : Cutoff f) (z : Regime k J κ) :
    ∀ᶠ N in atTop, ∃ A : Correction.Setup, A.F=f ∧ A.N=N ∧ A.κ=κ ∧ A.J=J ∧
      A.S.m=count N ∧ A.S=canonical A.S ∧
      ∃ s, Prepared (k-2) A s := by
  filter_upwards [actual_chart H z] with N h
  obtain ⟨A,g,a,b,c,d,r,x,s,u,y⟩ := h
  have w : Solved k A.J A.κ A.N A.S (profiles H k J κ) x s := by rwa [c,b,a]
  have e : k+55≤A.J := c.symm ▸ z.order
  exact ⟨A,g,a,b,c,d,r,s,y,corrected_jets e w,rates w⟩

theorem near_switch [hk : Fact (2≤k)] (H : Cutoff f) (z : Regime k J κ) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ A : Correction.Setup, A.F=f ∧ A.N=n ∧ A.κ=κ ∧ A.J=J ∧
      A.S.m=count n ∧ A.S=canonical A.S ∧ ∃ s, Prepared (k-2) A s ∧
        ∀ᶠ τ in 𝓝[<] (0:ℝ), ∃ G, Correction.Target f A.S n κ
          ((Correction.total A (path s)).y τ) G := by
  have r : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [r.eventually (prepared H z),Correction.eventually_target f z.pos
    z.range.2 (by norm_num : (0:ℝ)≤9) 1] with n h l e
  obtain ⟨A,g,a,b,c,d,i,s,u⟩ := h
  refine ⟨A,g,a,b,c,d,i,s,u,?_⟩
  let X := Correction.total A (path s)
  filter_upwards [near_error u.regular u.real] with τ y
  rw [a,b] at y
  have w := l.2 e A.S d A.J _ y
  have p : EvenHeat.Background.past f A.S n κ A.J 0 +
      (endError (path s)+(X.y τ-X.y 0)) = X.y τ := by
    have v := MaterialPhase.at_zero A (path s)
    rw [g,a,b] at v
    rw [←add_assoc,←v]
    rw [add_comm,sub_add_cancel]
  rw [p] at w
  exact ⟨_,w⟩

end

/-! ## Joint continuity of all physical fields through both turns -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}
open MaterialPhase ProfileConstruction
variable {v : Correction.Path} {Φ : Correction.Fields} {f : Pulse.Family}

structure ClosedChart (Φ : Correction.Fields) : Prop extends ClosedJets Φ where
  strain : Closed Φ.b
  turn : Closed (fun t _ => Φ.a t)
  quotient : Closed Φ.r
  current : Closed Φ.I

theorem closed_pulse (A : Correction.Setup) : Closed (A.F.B A.l A.N) :=
  closed_fast (A:=A) A.F.fast_B (fun _ h => (A.F.B_smooth A.gain A.large h).continuous)

theorem closed_ratio (A : Correction.Setup) :
    Closed (fun t q => A.F.B A.l A.N t q / sin q) := by
  obtain ⟨H⟩ := cutoff_exists A.F
  have e : (fun t q => A.F.B A.l A.N t q / sin q) =
      (fun t q => A.F.B A.l A.N t q * H.val q) := by
    funext t q
    by_cases b : Pulse.Fold.angle q ∈ A.F.A.K
    · rw [div_eq_mul_inv,inv_eq_of_mul_eq_one_right (H.pulse _ b)]
    rw [A.F.absent_B b,zero_div,zero_mul]
  rw [e]
  exact ContinuousOn.mul (closed_pulse A) (H.cont.comp continuous_snd).continuousOn

theorem all_closed (h : TimePath j v) (A : Correction.Setup) :
    ClosedChart (Correction.total A v) := by
  have i := closed_fast (A:=A) A.F.fast_I
    (fun _ b => (A.F.I_smooth A.gain A.large b).continuous)
  have y : Closed (fun t _ => (v t 0).A) :=
    (Continuous.comp h.turn.cont (continuous_fst.prodMk continuous_const)).continuousOn
  have r : Closed (fun t q => (v t q).r) := Continuous.continuousOn h.quotient.cont
  have b : Closed (fun t q => (v t q).B) := Continuous.continuousOn h.strain.cont
  have z : Closed (fun t q => (v t q).U) := Continuous.continuousOn h.current.cont
  exact ⟨closed h A,(closed_pulse A).add b.scaled,y.scaled,(closed_ratio A).add r.scaled,
    i.add z.scaled⟩

theorem strain_period (A : Correction.Setup) (s : ℝ → State) :
    Function.Periodic ((Correction.total A (path s)).b t) (2*π) := by
  have y : Function.Periodic (A.F.B A.l A.N t) (2*π) := by
    simpa only [Nat.cast_ofNat] using (A.F.B_symm A.gain A.large t).period.nat_mul 2
  intro q
  change A.F.B A.l A.N t (q+2*π) + Correction.scale t * (path s t (q+2*π)).B =
    A.F.B A.l A.N t q + Correction.scale t * (path s t q).B
  rw [y q,show (path s t (q+2*π)).B=(path s t q).B from slot_period s t .b q]

theorem flux_period (y : Realized A s) (h : t<0) :
    Function.Periodic ((Correction.total A (path s)).I t) (2*π) :=
  (sound y).flux_period h (strain_period A s)

end

/-! ## An actual embedded target on an entire interior time interval -/

section
open FieldAlgebra CorrectionEstimates ChartRecovery
open SlowHeat.Parameters TimeFourier TimeAlgebra
open MovingDensity (State R Slot)
variable {N κ α t q a b C : ℝ} {k J j ℓ : ℕ}
variable {A : Correction.Setup} {s : ℝ → State} {x : SpectralData.Solution}
variable {p : Background} {F G : Field} {U : ℝ → ℝ → ℂ} {m : SlowHeat.Band}
open MaterialPhase ProfileConstruction
variable {v : Correction.Path} {Φ : Correction.Fields} {f : Pulse.Family}

theorem interior_window (f : Pulse.Family) (a : 0<κ) (b : κ≤1/10000) :
    ∀ᶠ n : ℕ in atTop, Even n → ∃ S : SlowHeat.Band, S.m=count n ∧
      ∃ Φ : Correction.Fields, Chart.Sound Φ ∧ ClosedChart Φ ∧ Pinned Φ ∧
        (∀ t≤0, EvenHeat.Background.Embedded (Φ.y t) (base n κ)) ∧
        (∀ t<0, Function.Periodic (Φ.I t) (2*π)) ∧
        ∃ τ<0, ∀ t∈Ioo τ 0, ∃ G, Correction.Target f S n κ (Φ.y t) G := by
  let _ : Fact (2≤(3:ℕ)) := ⟨by decide⟩
  obtain ⟨H⟩ := cutoff_exists f
  have z : Regime 3 58 κ := ⟨by decide,a,a.le,b⟩
  filter_upwards [near_switch H z] with n h e
  obtain ⟨A,_,r,u,_,d,_,s,w,y⟩ := h e
  refine ⟨A.S,d,Correction.total A (path s),sound w.real,all_closed w.regular A,
    correction_pin A w.size.bounded,?_,fun _ i => flux_period w.real i,?_⟩
  · intro t l
    have j := w.real.safe.embedded w.real.solves l
    rwa [Correction.Setup.e,r,u] at j
  obtain ⟨τ,l,i⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp y
  exact ⟨τ,l,fun _ p => i p⟩

end

end ChartRegularity

end MigrationGeometry.Carrier

#print axioms MigrationGeometry.Carrier.ChartRegularity.trace
#print axioms MigrationGeometry.Carrier.ChartRegularity.closed
#print axioms MigrationGeometry.Carrier.ChartRegularity.sound
#print axioms MigrationGeometry.Carrier.ChartRegularity.rates
#print axioms MigrationGeometry.Carrier.ChartRegularity.terminal_limit
#print axioms MigrationGeometry.Carrier.ChartRegularity.near_error
#print axioms MigrationGeometry.Carrier.ChartRegularity.prepared
#print axioms MigrationGeometry.Carrier.ChartRegularity.near_switch
#print axioms MigrationGeometry.Carrier.ChartRegularity.closed_ratio
#print axioms MigrationGeometry.Carrier.ChartRegularity.all_closed
#print axioms MigrationGeometry.Carrier.ChartRegularity.strain_period
#print axioms MigrationGeometry.Carrier.ChartRegularity.flux_period
#print axioms MigrationGeometry.Carrier.ChartRegularity.interior_window
